#set document(author: "Xiru An", title: "Interleaved rectangles and integer distances in the plane")
#let ink=rgb("#183f57")
#set page(paper:"a4",margin:(x:24mm,top:23mm,bottom:23mm),numbering:"1",header:context {
 set text(fill:ink,size:9pt)
 [JSP-000793 · Erdős 953 and 466 #h(1fr) Xiru An #h(1em) 29 December 2026]
 v(3pt)
 line(length:100%,stroke:0.45pt+rgb("#adc1cb"))
})
#set text(font:"Libertinus Serif",size:12pt,lang:"en")
#set par(justify:true,leading:0.76em,spacing:1em)
#show heading.where(level:1):set text(size:15pt,fill:ink)
#show link:set text(fill:ink)
#align(center,text(size:17pt,weight:"bold",fill:ink)[Interleaved rectangles and integer distances in the plane])
#align(center)[Xiru An]

*Abstract.* Let $M(R)$ be the supremum of the areas of measurable subsets of the open disk of radius $R$ in the plane avoiding positive integer distances. Write $N(R,delta)$ for the largest number of points in this disk such that every distance between different points lies at distance at least $delta$ from $ZZ$, including zero.

*Theorem 1 (area and packing).* For each fixed $A>0$, as $R$ tends to infinity,
$ M(R) asymp sqrt(R), quad N(R,delta) asymp_A delta^(-2) sqrt(R)
  quad (0 < sqrt(delta) ln R <= A). $
The area constants are absolute. The packing constants are uniform in this range. The explicit lower bound in Section 4 also applies for fixed small $delta$.

The area order follows from the ProofMesh lower bound and Chojecki’s upper bound. Our construction gives rectangles of width comparable to $(log R)^(-2)$ and hence grids at a range of spacings. Section 3 presents the area upper bound following Chojecki. Section 5 explains the recursive variant used in Lean. We determine growth up to constant factors. The exact supremum for a given radius and the optimal leading constant remain outside this result.

= 1. Two indices on one horizontal axis

Fix $n>=1$, and put $B=8^n$, $h=ceil(log_2 n)$, $K=4^h$. Thus $h<=n$ and $n^2<=K<4n^2$. For $0<=i<B$ write $i=sum_(r=0)^(n-1)i_r 8^r$ in base eight. For $0<=a<K$ write $A=a 4^(n-h)=sum_(r=0)^(n-1) a_r 4^r$ in base four, padding at the low end. Define
$ H(i,a)=1000 sum_(r=0)^(n-1)(i_r+8a_r)64^r,
quad t(a)=10^(-7) a/K, $
$ q_r=2^(r-n)+(r+1)/sqrt(K), quad
Y(i)=i+sum_(r=0)^(n-1) i_r 8^r q_r. $
Use the $B K$ closed rectangles with centres $(H(i,a)+t(a),Y(i))$, horizontal half-width $w=10^(-8)/K$ and vertical half-height $1/4$. Since $q_r<=2$, $0<=Y(i)<3B$ and $0<=H(i,a)<500B^2$, every rectangle lies strictly in the disk of radius $1000 B^2$.

*The design.* Each horizontal digit has room for both indices. If the highest differing digit changes the copy index, the small horizontal shift points in the direction of increasing integer coordinate. If only the row digit changes there, the increase of $q_r$ guarantees a vertical gap large enough to compensate for a horizontal shift in the wrong direction. The two summands of $q_r$ cover, respectively, the variation of the copy phase and the width of a rectangle.

#pagebreak()
= 2. Uniform clearance

Take arbitrary points of two different rectangles. Let $k$ be the largest index at which their combined digits differ. Order them by their integer coordinates and write $H>0$ for the integer difference. Each digit lies in $[0,31]$ and its decomposition is unique. The lower digits cost less than $31 dot 64^k/63$ before scaling. Hence
$ 500 dot 64^k < H < 32000 dot 64^k. $
Write the horizontal difference as $H+e$, the absolute vertical difference as $d$, and the distance as $s$. Put $u=4^(k-n)$ and $v=1/K$. The copy indices satisfy $abs(a-a')/K=abs(A-A')/4^n < 4u$. Consequently
$ abs(e) <= 4 dot 10^(-7) u+2 dot 10^(-8) v, quad d <= 3 dot 8^(k+1)+1/2 < 25 dot 8^k. $
The latter bound uses cancellation of the common higher digits of both parts of $Y$. Thus
$ s-H=e+d^2/(s+H+e) <= abs(e)+625 dot 64^k/(2(H-abs(e))) < 0.64. $

*Different copy digits at level $k$.* Since $8>7$, the sign of the leading difference agrees with the order of the copy indices. Hence $e>=10^(-7)v-2w=8w$ and $s-H>=8w$.

*Equal copy digits at level $k$.* The row digit increases. The term $i$ in $Y$ increases by at least one, more than the total vertical perturbation. With $q_(-1)=0$, the lower digits of the weighted sum can remove at most $(8^k-1)q_(k-1)$. It follows that
$ d >= 8^k (q_k-q_(k-1)) >= 8^k (sqrt(u)/2+sqrt(v)). $
In particular, using $2H abs(e) <= 64^k (0.0256u+0.00128v)$,
$ s^2-H^2 >= d^2-2H abs(e) >= 64^k (0.22u+0.99v). $
Since $s+H<65000 dot 64^k$, again $s-H>=8w$. Thus in both cases $H+8w <= s < H+0.64$. This proves disjointness and clearance for every cross pair. Each single rectangle has diameter less than one.

*Area and packing.* The union has area $B K w=10^(-8) B$. For $0<delta<=w$, a grid of spacing $delta$ in each rectangle gives at least its area divided by $delta^2$ points, using $floor(l/delta)+1$ positions per side of length $l$. Internal distances lie in $[delta,0.51]$. For any $R>=64000$ take $n$ maximal with $1000 dot 64^n<=R$. Then $B>sqrt(R/64000)$ and $w>10^(-9)/(log_8 R)^2$, proving the area lower bound and the packing bound in this narrower range.

#pagebreak()
= 3. The area upper bound

Let $E$ be a compact admissible subset of the disk. For $b>0$, periodize $f_b(x)=op("Re")(b+i x)^(-2)$ with period one. The periodization has nonnegative Fourier coefficients. Indeed,
$ f_b(x)=integral_0^infinity t e^(-b t) cos(t x) dif t, $
so Fourier inversion gives the coefficient at $j in ZZ$ as $2 pi^2 abs(j) exp(-2 pi b abs(j))$. The periodization converges uniformly on a period and the coefficients are summable. Average this function of the projection of a displacement over unit directions. Its double integral over $E times E$ is nonnegative since each exponential yields a squared Fourier modulus.

At length $r$ the average equals
$ sum_(m in ZZ) op("Re") frac(b+i m, ((b+i m)^2+r^2)^(3/2)). $
Indeed the angular mean of $(z+i r cos theta)^(-1)$ is $(z^2+r^2)^(-1/2)$ for $op("Re") z>0$, by the tangent half-angle substitution for positive real $z$ and then analytic continuation. Use the principal square root and differentiate in $z$.

The $m=0$ term is $b/(b^2+r^2)^(3/2)$, of plane integral $2 pi$, so it contributes at most $2 pi abs(E)$. For $m!=0$ the limit as $b$ decreases to zero is zero when $abs(m)<r$, and $-abs(m)/(m^2-r^2)^(3/2)$ when $abs(m)>r$. This sign follows by approaching the negative real axis from the side of $m$. The compact set of distances misses the positive integers. Convergence for bounded nonzero $m$ is uniform there, and the tails are uniformly $O(abs(m)^(-2))$ for $abs(m)>4R+2$ and $0<b<1$.

Keep the two terms with $abs(m)=floor(r)+1$ in the limit. Since $m^2-r^2<=2abs(m)$, their sum is at most $-1/sqrt(2(2R+1))$. Thus
$ 0 <= 2 pi abs(E) - abs(E)^2/sqrt(2(2R+1)). $
Inner regularity gives $M(R)<=2 pi sqrt(2(2R+1))$. Disjoint disks of radius $delta/4$ around any admissible packing avoid positive integer distances and lie in the disk of radius $R+delta$. The packing upper bound follows.

#v(4pt)
#set text(size:9.8pt)
*Sources.* #link("https://www.erdosproblems.com/953")[Erdős 953] and #link("https://www.erdosproblems.com/466")[466]. P. Chojecki, #link("https://www.ulam.ai/research/erdos953-short.pdf")[#emph[The order of growth of planar sets avoiding integer distances]], Theorems 1 and 3. #link("https://github.com/OurGoldbachProofs/erdos-p953")[ProofMesh, Lean area lower bound] and #link("https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10137")[December 12 record]. For Sárközy's distance comparison see #link("https://arxiv.org/abs/2605.06621")[Goenka and Moore, Lemma 3.1]. See also the continuous argument discussed by #link("https://www.erdosproblems.com/forum/thread/953#post-6011")[Sothanaphan] and #link("https://www.erdosproblems.com/forum/thread/953#post-6335")[Kovač]. The earlier #link("https://github.com/TheJustinSunPrize/awards/pull/4622")[JSP submission 4622] motivated our investigation. We make no priority claim for the area estimate.


#pagebreak()
#set text(size:12pt)
= 4. A variable horizontal scale

*Theorem 2 (explicit packing bound).* For $R>=81000$ and $0<delta<=10^(-8)$ the construction can be varied to give
$ N(R,delta) >= frac(10^(-8),9 sqrt(1000)) delta^(-2) sqrt(R) exp(-301 sqrt(delta) log R). $
Here and below $log$ has base $e$. In particular the two bounds match up to factors depending only on $A$ throughout $sqrt(delta) log R <= A$.

*Proof.* Let $D=8+10^4 sqrt(delta)<=9$. Take $n$ maximal with $1000D^(2n)<=R$, and $h=min(n,floor(log_4 (10^(-8)/delta)))$. Retain the indices, phases and rectangles from Section 1, so $K=4^h$ and $w=10^(-8)/K>=delta$. Replace the coordinates by
$ H(i,a)=floor(1000 sum_(r=0)^(n-1)(i_r+8a_r) D^(2r)), $
$ Y(i)=sum_(r=0)^(n-1) i_r D^r + 2^(-n) sum_(r=0)^(n-1) i_r (2D)^r. $
The rectangles still fit since $H(i,a)<500 D^(2n)$ and $Y(i)<2 D^n$. For two labels, use the notation of Section 2. Rounding changes a difference by less than one, so $500 D^(2k)<H<32000 D^(2k)$ by the same geometric sum. The higher digits cancel, giving $d<17D^k$ and $s-H<1/2$. Different copy digits at level $k$ again give $s-H>=8w$. For equal copy digits the row digit increases.

*Coarse levels.* If $k>=n-h$, then $1/K<=u=4^(k-n)$, $abs(e)<=5 dot 10^(-7) u$ and $delta<=10^(-8) u$. The first sum in $Y$ increases by at least one. The second increases by at least $(1-7/(2D-1))2^(k-n)D^k$. Thus $d^2>=u D^(2k)/4$. This exceeds $2H(abs(e)+delta)+delta^2$, giving $s>H+delta$.

*Fine levels.* If $k<n-h$, then $a=a'$, $h<n$, $w<4delta$ and $abs(e)<=2w$. The second sum increases. The first supplies
$ d >= frac(D-8,D-1) D^k + frac(7,D-1)-1/2 >= 1250 sqrt(delta) D^k. $
Again $d^2>2H(abs(e)+delta)+delta^2$ since $1250^2>64000 dot 9+1$.

Grids now give $10^(-8) 8^n/delta^2$ points or more. To conclude, use $D^n>sqrt(R)/(9 sqrt(1000))$, $log(D/8)<=1250 sqrt(delta)$ and $n<=log R/(2 log 8)$. Indeed,
$ 8^n = D^n exp(-n log(D/8)) >= D^n exp(-301 sqrt(delta) log R), $
since $1250/(2 log 8)<301$. For each fixed $A>0$, the condition $sqrt(delta) log R<=A$ forces $delta<=10^(-8)$ once $log R>=10^4 A$. The exponential factor is then at least $exp(-301A)$. Together with Section 3 this proves Theorem 1.

#pagebreak()
= 5. Recursive proof in Lean

The formal proof uses the variable scale of Section 4 for both conclusions. We describe the changes so that the proof can be checked independently. Put $t=sqrt(delta)$, $D=8+10^4 t$. At depth $n$ start with $B=D^n$, $z=1$, $p=10^(-8)$. A subtree of depth $k$ has $B=D^k$ and returns at least $p 8^k/delta^2$ points $(H+e,y)$ with integer $H$ and
$ 0<= H <= 495 B^2, quad 0<=e<=4p-delta, quad
0<=y<=(1-1200t+z/2)B-1/4. $
We maintain $delta<=p<=10^(-8)$ and either $p<=10^(-8) z^2$ or $p<4delta$.

*Recursion.* At depth zero use a grid of spacing $delta$ on $[0,2p] times [0,1/2]$, starting at the origin. At positive depth set $m=4$ if $p>=4delta$ and $m=1$ otherwise. With $q=p/m$ and $b=B/D$, take a child with parameters $(b,z/2,q)$. For $0<=i<8$ and $0<=a<m$ translate the three components $(H,e,y)$ of each child point by
$ ((i+8a) floor(1000 b^2), quad 4 q a, quad i(1+z/2)b). $
This rounds each place value separately and changes the phase spacing. The count multiplies by $8m$. The integer bound uses $31000+495<=495 D^2$. The vertical bound follows from $8-1200t+15z/4 <= D(1-1200t+z/2)$.

*Separation.* Compare distinct leading digits in increasing order. Their integer difference $L$ lies between $500 b^2$ and $32000 b^2$. Write $E$ and $d$ for the signed phase and height differences. Then $abs(E)<=10^(-3)$ and $abs(d)<=17b$, giving distance at most $L+1-delta$. If the copy digit changes, $E>=delta$. Otherwise $delta-E<=4q$ and $d>=(1200t+z/4)b$. Since $q<=z^2/(4 dot 10^8)$ or $q<=4delta$, we have
$ 64001 b^2 (delta-E) <= d^2. $
Squaring gives distance at least $L+delta$ when $E<delta$. Equal leading digits reduce to the child. The scale calculation of Section 4 now applies, even for $R>=1000$ by allowing depth zero.

*Extremal functions.* Choose $delta=(10000+log R)^(-2)$. Disjoint closed disks of radius $delta/4$ about these points lie in the open disk and avoid positive integer distances. Their total area proves the lower estimate. The formal upper estimates use #link("https://github.com/AllenGrahamHart/FormalConjectures-Bench/tree/0d031f7212150df788f4fa38c26cfc3fc729f3d0/formalizations/erdos953")[Allen Graham Hart’s Lean proof] of the robust bound and its measurable reduction. Inclusion transfers them to open disks.
