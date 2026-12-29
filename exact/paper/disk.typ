#set document(author:"Xiru An",title:"The maximum area avoiding integer distances in a disk")
#let ink = rgb("#123d55")
#let teal = rgb("#16605e")
#set page(paper:"a4",margin:(x:23mm,top:23mm,bottom:22mm),numbering:"1",header:context {
 set text(size:9pt,fill:ink)
 [JSP-000793 · Erdős 953 #h(1fr) Xiru An #h(1em) 29 December 2026]
 v(3pt)
 line(length:100%,stroke:0.45pt+rgb("#adc1cb"))
})
#set text(font:"Libertinus Serif",lang:"en",size:12pt)
#set par(justify:true,leading:0.69em,spacing:0.83em)
#show heading.where(level:1):set text(size:15pt,fill:ink)
#show link:set text(fill:ink)
#let refs(names) = block(above:6pt,below:12pt,breakable:false)[
  #set text(size:9.4pt,fill:teal)
  #text(weight:"bold")[Lean] #h(3pt) #raw(names.split(" ").join("  ·  "))
]
#let tag(body) = text(fill:ink,weight:"bold",body)
#align(center)[
#text(size:17.6pt,fill:ink,weight:"bold")[The maximum area avoiding integer distances in a disk]#v(2pt)
Xiru An
]

*Abstract.* We give an exact series for the largest area of a measurable set in a prescribed disk avoiding positive integer distances. In the open disk each partial sum is the area of an admissible finite union of squares. To prove attainment of the limit, we show that every maximizing sequence of Borel sets in the open disk has a subsequence converging in symmetric difference to a maximizer. All four results below have proofs in Lean 4.

= 1. The problem and the formula

Let $D_R=B(0,R)$ be the open disk in $RR^2$ of radius $R>=0$. Call $E$ admissible if $norm(x-y)$ is never a positive integer for $x,y in E$. Write $abs(E)$ for Lebesgue area and $M(R)$ for the supremum over admissible Borel subsets of $D_R$. The question appears in #link("https://users.renyi.hu/~p_erdos/1977-27.pdf#page=27")[Erdős (1977), p. 27 of the scan].

For integers $n>=5$ and $m>=0$, put $V_m=([-m,m]∩ZZ)^2$. A subset $S subset.eq V_m$ passes the tests if
$ forall p in S, quad m>=2 quad "and" quad norm(p)^2 < (m-2)^2, $
$ norm(p-q)^2 in.not [(n k-4)^2,(n k+4)^2] quad (p,q in S, quad k=1,dots,2m). $
Both tests quantify over elements of $S$, so the empty set always passes. Let $alpha(n,m)$ be the largest cardinality that passes. Section 3 evaluates it by a finite weighted sum. Set
$ A_n (R)=frac(alpha(n,floor(n R)),n^2), quad n_j=2^(j+3), quad P_j (R)=A_(n_j)(R). $
#block(fill:rgb("#edf5f4"),inset:9pt,width:100%)[
#tag[Theorem A · Maximum.] For every $B(c,R) subset.eq D subset.eq overline(B)(c,R)$ the largest area of an admissible Lebesgue measurable subset of $D$ exists and equals
$ M(R) = lim_(n -> infinity) A_n (R) = sum_(j=0)^infinity g_j (R), quad g_j (R)>=0, $
where $g_0=P_0$ and $g_(j+1)=P_(j+1)-P_j$.
]
#refs("Paper.maximum")

#tag[Theorem B · Partial sums.] The sum through $j$ equals $P_j (R)$ and is an admissible area in $D$. In $D_R$ it is realized by a finite union of half-open squares. The partial sums converge from below uniformly on every interval $[0,L]$, $L>0$.
#refs("Paper.realization Paper.squares Paper.uniform")

#tag[Theorem C · Compactness.] If admissible Borel sets $E_j subset.eq D_R$ satisfy $abs(E_j) -> M(R)$, then for some strictly increasing $phi$ and some admissible Borel $T subset.eq D_R$,
$ abs(T)=M(R), quad abs(E_(phi(j)) triangle T) -> 0, $
where $triangle$ denotes symmetric difference.
#refs("Max.maximizing_compact")

#tag[Corollary D · Small disks.] For $0<=R<=1/2$ the maximum in $D$ is $pi R^2$.
#refs("small_any_disk")

#pagebreak()
= 2. Finite approximations

#tag[Disk conventions.] The set of possible areas in Theorem A is exactly the one used to define $M(R)$. Given a Lebesgue measurable competitor, first take a Borel *subset* of the same area. Intersect it with $B(c,R)$ and translate by $-c$. The discarded part on the boundary has zero area, and taking subsets preserves the exclusion for every pair. Conversely, translating any competitor in $D_R$ by $c$ puts it in $D$. The empty set realizes zero and the area of the disk bounds all competitors. When $R<=1/2$, any two distinct points in $D_R$ have distance strictly less than one. This proves Corollary D.
#refs("disk_areas area_zero bounded small_disk small_any_disk")

#tag[From sites to squares.] Each $p in ZZ^2$ indexes the half-open square
$ C_p = p/n + [0,1/n)^2. $
These squares partition the plane. A point in $C_p$ is at distance at most $2/n$ from its anchor $p/n$. A finite union over $p in S$ is Borel and has area $abs(S)/n^2$, with $abs(S)$ here denoting cardinality.
#refs("Mesh.index_iff Mesh.near Mesh.region_meas Mesh.region_area")

Suppose $S$ passes the tests with $m=floor(n R)$. The first test places each square strictly inside $D_R$. For every $p,q in S$ and every positive integer $k$,
$ abs(norm(p-q)-n k)>4. $
For $k<=2m$ this follows by taking square roots, since $n k>4$. For $k>2m$ use $norm(p-q)<2m$ and $n>=5$. Moving from the two anchors to points in their squares changes the distance by at most $4/n$. Thus the union avoids the forbidden distances, even for two points in a single square. A largest passing set exists by finiteness. Its union realizes $A_n (R)$.
#refs("Mesh.valid_radius Mesh.valid_gap Mesh.change_dist Mesh.winner Mesh.safe_region")

#tag[From compact sets to sites.] Let $K subset D_R$ be compact and admissible. The compact images of $K$ under the norm and of $K times K$ under distance give a common margin $eta>0$ with
$ norm(x)+eta<R, quad abs(norm(x-y)-k)>eta $
for $x,y in K$ and every positive integer $k$. Indeed, the positive integers form a closed set disjoint from the distance image. The assertions are vacuous for empty $K$.

Take $n eta>8$ and select the indices of all squares meeting $K$. For $x in C_p ∩ K$,
$ norm(p)+2 <= n norm(x)+4 < n R-4 < floor(n R). $
Thus $p in V_m$ and the first test holds. For $y in C_q ∩ K$, the distance estimate gives
$ abs(norm(p-q)-n k) >= n abs(norm(x-y)-k)-4 > 4. $
The selected squares cover $K$, so $abs(K)<=A_n (R)$. The same margin works at every larger radius.
#refs("Mesh.margins Mesh.site_bound Mesh.pair_guard Mesh.cover")

If $0<=a<M(R)$, inner regularity gives such a compact $K$ of area greater than $a$ inside an admissible Borel set. For $a<0$ the lower bound is automatic. Thus for every $a<M(R)$, eventually $A_n (r)>a$ simultaneously for all $r>=R$. Together with $A_n (R)<=M(R)$ this proves the limit in Theorem A.
#refs("Mesh.eventual_lower Mesh.exact_area")

#pagebreak()
= 3. The series and its partial sums

#tag[Finite evaluation.] Write $cal(F)_(n,m)$ for the family of subsets passing both tests. Define
$ b_m=2^(abs(V_m))+1, quad Z(n,m)=sum_(S in cal(F)_(n,m)) b_m^(abs(S)), quad
d(n,m)=floor(log_(b_m) Z(n,m)). $
The integer logarithm picks out the highest occupied digit position. Put $a=alpha(n,m)$. A passing set of size $a$ contributes $b_m^a$, while every term is at most $b_m^a$. There are at most $2^(abs(V_m))$ terms. Thus
$ b_m^a <= Z(n,m) <= (b_m-1)b_m^a < b_m^(a+1), $
so $d(n,m)=a$. In particular, $P_j (R)$ is given by $d(n_j,floor(n_j R))/n_j^2$. This is the expression used in the formal definition of $P_j$.
#refs("Mesh.digit_eq Paper.stage_eq")

#tag[Refinement.] For fixed $n>=5$, increasing $m$ preserves every passing set. Indeed, the first test only becomes weaker and the distance estimate of Section 2 already holds for every positive integer. Moreover,
$ 4 alpha(n,m) <= alpha(2n,2m). $
To see this, start with a largest passing set and replace each $p$ by the four sites $2p+e$ with $e in {0,1}^2$. Parity recovers $e$ and then $p$. Each new norm is at most $2 norm(p)+2<2m-2$. For any two new sites, indexed by $(p,e)$ and $(q,e')$, their distance differs from $2 norm(p-q)$ by at most four. The old gap from $n k$ was strictly greater than four, so the new gap from $2 n k$ is strictly greater than four as well. This includes $p=q$.
#refs("Mesh.alpha_mono Mesh.child_injective Mesh.child_dist Mesh.double")

Since $floor(2n R)>=2 floor(n R)$, it follows that $A_(2n)(R)>=A_n (R)$. Therefore $g_j (R)>=0$ for every $j$, and telescoping gives
$ sum_(i=0)^j g_i (R) = P_j (R) = A_(n_j)(R). $
Section 2 gives an admissible union of squares of this area, which we may translate into $D$. Since $n_j -> infinity$, the series sums to $M(R)$.
#refs("Paper.double_value Paper.term_nonneg Paper.telescope Paper.sum_eq Paper.squares")

#tag[Uniform convergence.] Restricting a competitor to a smaller open disk gives
$ M(R) <= M(r)+pi (R^2-r^2) quad (0<=r<=R). $
Fix $L,epsilon>0$ and an integer $h>4 pi L/epsilon$. Apply the last paragraph of Section 2 at the finitely many radii $i/h$ for $0<=i<=floor(h L)$ with lower targets $M(i/h)-epsilon/2$. One threshold for $n$ works for all of them. Given $R in [0,L]$, take $r=floor(h R)/h$. Beyond this threshold,
$ 0<=M(R)-A_n (R) < epsilon/2 + 2 pi L/h < epsilon. $
Taking $n=n_j$ proves Theorem B. It remains to prove that the limiting area is attained.
#refs("annulus uniform_disk Paper.uniform")

#pagebreak()
= 4. Weak limits and circular averages

#tag[Weak extraction.] Let $E_j$ be as in Theorem C and set $u_j=bold(1)_(E_j)$. The functions are bounded in $L^2(D_R)$. Identify this Hilbert space with its dual and use weak-star sequential compactness of the bounded dual ball, available by separability. Pass to a subsequence, retaining the index $j$, with weak limit $f$. Testing against indicators of Borel sets gives $0<=f<=1$ almost everywhere. Take a Borel representative clipped to $[0,1]$ and extend by zero outside $D_R$. Testing against the constant one on the disk gives $integral f=M(R)$.
#refs("Max.flag_disk Max.flag_mass Max.seq_weak Max.compact_disk")

Set $d_j=u_j-f$. For any finite measure $nu$ absolutely continuous with respect to area, we have $integral d_j dif nu -> 0$. Indeed, restrict $nu$ to $D_R$ and truncate its Radon–Nikodym density $rho$ at $m$. The bounded function $min(rho,m)$ is an $L^2$ test there. The remaining error is at most $integral_(D_R) (rho-min(rho,m))$, uniformly in $j$, since $abs(d_j)<=1$. This bound tends to zero.
#refs("Max.weak_ac Max.test_global")

#tag[Two shifts.] Fix $w!=0$, let $w^perp$ be its counterclockwise right-angle rotation, and set
$ r_t=sqrt(1-t^2), quad v(t)=r_t w+t w^perp, quad A g(x)=integral_(-1)^1 g(x+v(t)) dif t. $
We use Lebesgue measure on $I=(-1,1)$. Then $norm(v(t))=norm(w)$ on $I$ and $v(0)=w$. For each $x$, the image of Lebesgue measure on $I^2$ under
$ (s,t) ↦ x-v(s)+v(t) $
is absolutely continuous with respect to area. To prove this, write the displacement from $x$ in the basis $(w,w^perp)$ as $(a,b)=(r_t-r_s,t-s)$. If $s!=t$, the two identities $r_u^2+u^2=1$ for $u=s,t$ give
$ (r_t+r_s)^2 = frac((4-a^2-b^2)b^2,a^2+b^2), quad
t+s = -frac(a,b)(r_t+r_s). $
The positive square root recovers $r_t+r_s$, hence also $s,t$ from their sum and difference. This inverse is differentiable where $b!=0$ and the radicand is positive. The preimage of a planar null set off the diagonal is contained in the image of a null set under this differentiable inverse, hence is null. The diagonal is null too.
#refs("Max.arc_len Max.arc_zero Max.decode Max.smooth_decoder Max.chord_ac")

#tag[Strong convergence after averaging.] Fubini and translation invariance give
$ integral_(RR^2) (A d_j)^2 = integral_(D_R) d_j (x)
  (integral_I integral_I d_j (x-v(s)+v(t)) dif t dif s) dif x. $
Here $d_j$ is bounded and integrable, and the parameter measure is finite. For each $x$ the double integral tends to zero by the preceding absolute continuity and the extended test. Its magnitude is at most four. Dominated convergence on the disk now gives $integral_(RR^2) (A d_j)^2 -> 0$.
#refs("Max.square_avg Max.twice_b Max.smooth_limit")

#pagebreak()
= 5. Attainment and pointwise avoidance

#tag[Vanishing overlaps.] Take $w$ of positive integer length and retain the notation of Section 4. Wherever $u_j (x)=1$, avoidance implies $u_j (x+v(t))=0$ for every $t in I$, and thus $A u_j (x)=0$. Consequently
$ 0<=u_j (x)(A f(x))^2 <= (A d_j (x))^2. $
Integrate over $D_R$. By weak convergence with the bounded test $(A f)^2$, the left integral tends to $integral_(D_R) f(A f)^2$. The right integral tends to zero by Section 4. Hence $integral_(D_R) f(A f)^2=0$. Put $S={x:f(x)>0}$. Then $A f=0$ almost everywhere on $S$. Nonnegativity and Fubini imply
$ abs(S ∩ (S-v(t)))=0 quad "for almost every" t in I. $
The exceptional set may depend on $w$.
#refs("Max.arc_zero_avg Max.no_overlap")

#tag[Eliminating exceptional pairs.] By the Lebesgue density theorem there is a Borel subset $T subset.eq S$ of full measure in $S$ such that for each $x in T$ and all sufficiently small $r>0$,
$ abs(S ∩ overline(B)(x,r)) > 3/4 pi r^2. $
Suppose $x,y in T$ are a positive integer distance apart. Only now choose $w=y-x$. Take one small radius $r$ for which the density inequalities hold at both points. Continuity at zero gives a nonexceptional $t$ with $norm(v(t)-w)<r/10$. The sets
$ S ∩ overline(B)(x,r), quad (S ∩ overline(B)(y,r))-v(t) $
have null intersection, yet both lie in the closed disk of radius $11 r/10$ centered at $x$. Their combined area exceeds $3 pi r^2/2$, while the disk has area $121 pi r^2/100$. This contradiction proves that $T$ is admissible. No common set of good parameters for all directions is required.
#refs("Max.core Max.arc_cont Max.close_shift Max.cb_area Max.overlap")

#tag[The limiting set.] Since $0<=f<=bold(1)_S$ and $T subset.eq D_R$, we have
$ M(R) = integral f <= abs(S) = abs(T) <= M(R). $
Testing weak convergence with $bold(1)_S$ gives $abs(E_j ∩ T)=abs(E_j ∩ S) -> M(R)$ along the chosen subsequence. It follows that
$ abs(E_j triangle T)=abs(E_j)+abs(T)-2 abs(E_j ∩ T) -> 0. $
This proves Theorem C. For each $n>=5$ choose the union of squares of area $A_n (R)$ from Section 2. These sets form a maximizing sequence, so Theorem C supplies an admissible maximizer. The disk reduction in Section 2 and the series identity in Section 3 complete Theorem A.
#refs("Max.maximizing_compact Max.attain disk_areas Paper.maximum")

#v(3pt)
#line(length:100%,stroke:0.45pt+rgb("#adc1cb"))
#set text(size:10pt)
*Formalization.* Names in the Lean lines are relative to the namespace `JSP793`. The accompanying source uses Lean 4.27.0 and Mathlib. Uniform convergence here gives no explicit stopping rule.

*Source.* P. Erdős, #link("https://users.renyi.hu/~p_erdos/1977-27.pdf#page=27")[Problems and results on combinatorial number theory III], _Lecture Notes in Mathematics_ *626* (1977), 43–72, final paragraph before the references. See also #link("https://www.erdosproblems.com/953")[Erdős Problems 953] and #link("https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000793")[JSP-000793].

*Acknowledgment.* Xiru An used OpenAI Codex for research, writing and Lean formalization.
