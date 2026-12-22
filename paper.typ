#set document(title: "From short menus to top-k attention in long contexts", date: none)
#let ink = rgb("#162941")
#let tide = rgb("#00695f")
#let dim = rgb("#4b5f71")
#let ui = "Libertinus Serif"
#set page(paper: "a4", margin: (x: 25mm, top: 24mm, bottom: 23mm),
  header: context {set text(font: ui, size: 9pt, fill: dim)
    [SHORT MENUS AND LONG CONTEXTS #h(1fr) CHOICE THEORY  /  ATTENTION]
    v(4pt); line(length: 100%, stroke: .5pt + rgb("#aeccc8"))},
  footer: context {set text(font: ui, size: 9pt, fill: dim)
    [Research manuscript    /    v1.0    /    December 2026 #h(1fr) #counter(page).display("1")]}
)
#set text(font: "Libertinus Serif", size: 12.1pt, fill: ink, lang: "en")
#set par(justify: true, leading: .72em, spacing: 1.05em)
#show heading: set text(font: ui, fill: tide)
#show heading.where(level: 1): set text(size: 18pt)
#show heading.where(level: 2): set text(size: 13pt)
#show link: set text(fill: tide)
#show strong: set text(fill: tide)
#let label(s) = text(font: ui, size: 9.5pt, fill: tide, weight: "bold", tracking: .08em, s)
#let next(s) = {pagebreak(); heading(level: 1, s)}
#let thm(name, body) = block(above: 9pt, below: 9pt, width: 100%, inset: (left: 11pt, right: 7pt, y: 6pt), stroke: (left: 1.5pt+tide), fill: rgb("#f2f8f7"))[*#name* #body]
#let TV = math.op("TV")
#let reg = math.cal("R")
#let small(body)=text(size:10.7pt,body)
#let tab(..args)=table(stroke: (x,y)=> (bottom: .4pt + rgb("#aeccc8")), inset:(x:5pt,y:5pt),..args)
#let banner = table.cell.with(fill:rgb("#e8f3f1"))
#label[FINITE MIXTURES  /  SPARSE ATTENTION]
#v(6pt)
#text(size: 24pt, weight: "bold", font: ui)[From short menus to top-k attention in long contexts]
#v(6pt)

A search system can afford to read only a few passages closely. Several experts give each passage a score. Each expert divides a unit of attention among the passages on offer. A cheaper selector learns their average on short lists. If it succeeds on *every* short list, how much attention can it still miss in a long document?

*Abstract.* We study fixed, strictly positive scores. On each menu the teacher averages $H$ Luce rules and the student applies one Luce rule. We compare their worst total variation distance on menus of size at most $m$ with the loss of teacher probability from using the student's best $k$ items among $n$.

#thm[Main result.][Write $L=n/m$ and assume $n≥m≥4k+2H$. The optimal uniform amplification grows as $L$ for two heads and $L^(3/2)$ for every fixed $H≥3$. One slot suffices to attain the latter exponent. With equal weights and $k≥H-1$ the upper bound improves to order $L$. Thus for three heads the distinction between one slot and two is essential.]

We also determine the joint dependence on length and error for one slot. The largest ratio occurs at local error of order $L^(-2)$. Using only menus that keep both rivals can give a quadratic amplification at three heads. We show what those menus hide. The proof selects a few blocks of alternatives, compares menus before and after a deletion and bounds the resulting second moments. It allows identical heads and arbitrarily small scores.

The position of the cutoff matters because a third strong candidate supplies another test of how the heads disagree. With three heads and three or more slots we obtain a length-independent bound proportional to the square root of the local error.

In a CPU study with two small language models we distinguish fixed scores from recomputed hidden states. A position jump improved mean coverage by 2.36 percentage points. One model at one length accounted for 2.28 of these points. Better coverage did not reliably improve next-token prediction.

#label[Scope]

All short menus are a strong requirement. A small average training loss alone gives no such certificate. We make no speed claim.

#next("1    A change of winner")
Two passages compete for one slot. The rest of the document consists of 32,768 ordinary positions. Each entry below is a positive weight. The last column gives the weight of one ordinary position.

#align(center)[#tab(columns:(1.45fr,1fr,1fr,1.2fr),align:(left,right,right,right),
  banner[*Rule*],banner[*A*],banner[*B*],banner[*Ordinary*],
  [Head 1],[98,304],[32,768],[1],
  [Head 2],[32,768],[98,304],[15],
  [Student],[16,352],[16,416],[2])]
With just A and B, the heads cancel and the student slightly prefers B. On the full set, the first head keeps four fifths of its mass on this pair. The second keeps only $4/19$. Averaging now gives A mass $31/95$ and B mass $17/95$. Choosing B loses $14/95$, about 14.74 percentage points.

For every set of at most 65 positions the error in total variation is at most $2832369/417149485$, about 0.679 percentage points. To check this, enumerate the presence of A and B and the count of ordinary positions. Their individual errors have the same sign, so adding them first preserves total variation. The maximum occurs with A alone and 64 ordinary positions. This is a useful clue. Deleting a strong rival can reveal a discrepancy invisible while both remain.

== What the example leaves open
Rank reversals already occur in random utility models. In fact, short menus can agree *exactly* with a single logit in far larger model classes while the full menu contains a hidden winner [1]. Here a fixed number of logit heads imposes a quantitative restriction. The question is how the worst error grows with the length ratio, uniformly over the scores.

The ranking criterion matters. A teacher can put too much probability on the best passage without changing the winner. Conversely, missing a nearly tied winner costs little. We measure the probability forgone, so that both the decision and its stakes enter the bound.

== The same effect at a smaller scale
With the same number of ordinary items, try three rows $(278528,245760,1)$, $(229376,294912,32)$ and $(278528,245760,63)$ against $(32767,32769,4)$. The worst TV up to size 65 is now about $0.00003084$. Choosing B costs $961/96696$, almost one percentage point. Section 8 explains why short tests can conceal such a large ratio.

#next("2    Model and statements")
For each nonempty menu $S subset.eq [n]$, let $a_(h)(S)=sum_(i in S) a_(h i)$ and $b(S)=sum_(i in S)b_i$, with every score positive. Set
$ P_(S)(i)=1/H sum_(h=1)^H a_(h i)/(a_(h)(S)), quad Q_(S)(i)=b_i/b(S), $
$ e_m=max_(1≤|S|≤m) TV(P_S,Q_S), quad TV(P,Q)=1/2 sum_i |P(i)-Q(i)|. $
Write $P,Q$ for the full laws. Choose $T,Z$ maximizing $P$ and $Q$ mass respectively among size-$k$ sets. Fix any tie convention. Define
$ R_k=P(T)-P(Z), quad reg_(H,k)(n,m,e)=sup_(e_m≤e) R_k. $
The supremum ranges over such score tables. Throughout, $1≤k$, $n≥m≥4k+2H$, $0≤e≤1$, and $L=n/m$. Subscripts on comparison symbols indicate allowed dependence of constants.

#thm[Theorem 1.][For one head $R_k≤2e_m$. For two heads $R_k≲L e_m$. For any fixed $H≥3$,
$ R_k≲_H min{1,L^(3/2)e_m,sqrt(L e_m),L e_m+L^2 e_m^(5/4)}. $
For $k=1$ each of these three head-count regimes is sharp up to constants, with $e_m$ replaced by $e$ and all bounds capped at 1. The minimum is sharp as a whole.]

#thm[Theorem 2.][For $H≥2$ and $k≥H-1$, $R_k≲_H L e_m$. At $k=H-1$ the envelope has order $min{1,L e}$. For $k≥H$ one also has $R_k≲_H sqrt(e_m)$, and the envelope has order $min{sqrt(e),L e}$ for fixed $H,k$.]

Theorem 1's uniform power is sharp even when the student ranking is strict at the cutoff. Section 9.4 removes the dependence of the length condition on $k$ for upper bounds. Section 10 gives more fixed-slot results for $k<H-1$. The uniform upper bound there does not assert sharpness separately at every slot count.

#next("3    Centering and the first bounds")
Write $A=T without Z$, $B=Z without T$, $U=A union B$. If $A$ is empty, the loss is zero. The two groups have equal size, and $b(A)≤b(B)$. Put $theta=b(A)/b(U)$. For $S supset.eq U$ define
$ f(S)=P_(S)(A)-theta P_(S)(U). $
Its student counterpart vanishes. The testing function has range of width one, so $|f(S)|≤ e_m$ on short menus. At full length $R_k≤2 f([n])$, since $theta≤1/2$. With one head, the full contrast equals the contrast on $U$ times a factor in $(0,1]$.

== Why interpolation stops too soon
For $H≥2$, put $d=H-1$. Divide the outside items into $J$ blocks of capacity $floor((m-|U|)/d)$, filling all but possibly one. Then $J=O_(H)(L)$. Scale each row to total one. Multiplying $f$ by all $H$ menu denominators gives
$ 1/H sum_h (a_(h)(A)-theta a_(h)(U)) product_(g≠h) a_(g)(S). $
As a function of the indicators for adding blocks, this has multilinear degree at most $d$. On the Boolean cube, replace powers of each indicator by that indicator. Every coefficient on $j$ blocks is an alternating sum of $2^j$ values on subcollections of those blocks. All such values have magnitude at most $e_m$ when $j≤d$. Evaluating at all ones therefore gives
$ R_k≤2e_m sum_(j=0)^(min(d,J)) binom(J,j) 2^j. $
This recovers the linear order at two heads. At three it gives a quadratic loss. The same argument applied to a single item's discrepancy after multiplying by the student denominator as well gives degree at most $H$. Thus exact agreement through size $H+1$ gives exact agreement on every menu, even outside our working range.

The first argument never drops A or B. The next page shows why using more equations of that same form cannot suffice.


#next("4    What a fixed base misses")
Use $M≥100$ identical ordinary items, $m=10$ and one slot. Give each head and the student unit total weight on A and B. The table specifies the weight of A and the total weight of all ordinary items.

#align(center)[#tab(columns:(1.3fr,1fr,1fr,1fr,1.4fr),align:(left,center,center,center,center),
  banner[*Weight*],banner[*Head 1*],banner[*Head 2*],banner[*Head 3*],banner[*Student*],
  [A],[$5/8$],[$1/4$],[$5/8$],[$1/2-M^(-2)$],
  [Ordinary total],[1],[2],[3],[2])]
Take both leaders and $r$ ordinary items, and put $z=r/M$. The excess mass on the two leaders is
$ D=1/3 (1/(1+z)-2/(1+2z)+1/(1+3z))
= (2z^2)/(3(1+z)(1+2z)(1+3z)). $
The three grouped errors are $5D/8+M^(-2)/(1+2z)$, $3D/8-M^(-2)/(1+2z)$ and $-D$. Consequently TV is at most $(2(m-2)^2/3+1)/M^2$ on this entire family. Yet at full length A and B have masses $53/288$ and $51/288$. The student loses $1/144$. Even allowing all choices of the other items cannot repair a bound of power $3/2$ based only on menus retaining this pair.

Drop B and keep one ordinary item. Its probability is now $24/(5M)+O(M^(-2))$ under the teacher and $4/M+O(M^(-2))$ under the student. This order-$1/M$ discrepancy is precisely what the fixed base missed.

== The role of the extra observation
The proof below uses a different base for each score table. It first bounds the variability of the added mass across heads. Then a test that removes the event of interest relates this variability to the degree of disagreement over the event. No recovery algorithm for the individual heads is required.

#next("5    Selecting a small core")
We prove the upper bounds of Theorem 1. Use $epsilon=e_m$ and let $bb(E)$ average over heads. The proof up to the fine bound works for arbitrary fixed mixture probabilities. Make blocks outside $U$ of capacity
$ q=floor(m/(2(H+2))). $
Here $H≥2$, so $q≥1$. At most $J≤(4(H+2)+1)L$ blocks suffice since $q≥m/(4(H+2))$. For each block use as its vector all $H$ head sums together with the student sum.

*Choice of blocks.* Take a maximum absolute determinant basis of the span, in any fixed coordinates on the span. This is the barycentric spanner argument [5]. Replacing one column proves that every block vector has coefficients of magnitude at most one. The empty basis works for no blocks. Adjoin these at most $H+1$ basis blocks to $U$ to obtain the core $C$. There is room for one further block. Index the remaining blocks by $j$.

For $F subset.eq C$ and block $j$ define random variables and student analogues
$ X=(a_(h)(F))/(a_(h)(C)), quad p=b(F)/b(C), quad
 t_j=(a_(h)(j))/(a_(h)(C)), quad s_j=b(j)/b(C). $
All four quantities lie in $[0,1]$. Indeed, the sum of all selected block scores is at most the core score in every coordinate. Let $d=X-p$. The core test gives $|bb(E) d|≤epsilon$. The linear combination of its block tests gives
$ |bb(E) t_j-s_j|≤2epsilon. $
To see this, put the basis coefficients on their corresponding blocks and zero elsewhere in $C$. The resulting test has range at most two. It is important that the student row was included in the same basis.

*Formal variant.* The Lean proof instead selects successive largest coordinate pivots and subtracts their multiples. Each elimination at most doubles the observed residual and the pivot itself costs one more unit. The resulting factor $b_*=3^(H+1)$ bounds both the ratios and the linear error multiplier. This trades constants for a rank-free induction.

#next("6    The cost of disagreement")
Fix one remaining block, omit its subscript and set $Delta=t-s$. The event tested on $C$ plus the block, the block itself on the same menu, and the block after deleting $F$ give
$ |bb(E)[d/(1+t)]|≤2epsilon, quad |bb(E)[t/(1+t)]-s/(1+s)|≤epsilon, $
$ |bb(E)[t/(1-X+t)]-s/(1-p+s)|≤epsilon. $
The first bound subtracts $p$ times the core mass test. All denominators are positive, even when $F=C$.

#thm[Lemma 3.][For each block one has
$ bb(E) Delta^2≤12epsilon, quad |bb(E)(d t)|≤17epsilon, quad bb(E)(t d^2)≤ 200epsilon. $]

*Proof.* Two exact identities are
$ Delta^2/(1+t)=Delta-(1+s)^2(t/(1+t)-s/(1+s)), $
$ d t=(1+2s)d-(1+s)^2 d/(1+t)+d Delta^2/(1+t). $
The core and addition tests bound the expectation of the first left side by $6epsilon$. This yields the first two claims using $|d|≤1$.

Write $W=1-p+s$ and $w=1-X+t=W-d+Delta$. Complete a square using the deletion test,
$ t(d-Delta)^2/w = W^2(t/w-s/W)-W Delta-t d+t Delta. $
The last term has expectation bounded in magnitude by $12epsilon+2epsilon$ because $t Delta=Delta^2+s Delta$. Thus the right side has expectation at most $(4+4+17+14)epsilon=39epsilon$. Now $w≤2$ and $t≤1$ imply $bb(E)(t d^2)≤(4 dot 39+2 dot 12)epsilon≤200epsilon$. $square$

This estimate prices disagreement only where the added block has mass. A direct unweighted variance bound on $d$ would be false. For example, give two heads opposite fixed preferences over two leaders and let all other scores tend to zero at the same rate. Every short-menu discrepancy from the symmetric student can tend to zero while the two heads keep disagreeing on the leaders.

#next("7    The three length scales")
Let $T_0=sum_j t_j$, $S_0=sum_j s_j$ and $Z_0=T_0-S_0$. The number of terms is at most $J$. Lemma 3 and Cauchy-Schwarz give
$ bb(E) Z_0^2≤12J^2 epsilon, quad |bb(E)(d T_0)|≤17J epsilon, quad bb(E)(T_0 d^2)≤200J epsilon. $
Control $G(F)=bb(E)[d/(1+T_0)]$. The difference $G(A)-G(B)$ dominates $R_k$ since $p_A≤p_B$. This argument works even for overlapping events ordered by their student masses.

*Uniform bound.* Expand using a secant through zero,
$ d/(1+T_0)=d-(d T_0)/(1+S_0)+(d T_0 Z_0)/((1+T_0)(1+S_0)). $
The last expectation in absolute value is at most $sqrt(bb(E)(T_0 d^2) bb(E) Z_0^2)/2$ since $sqrt(t)/(1+t)≤1/2$. Hence $|G(F)|≤(1+17J+25J^(3/2))epsilon$. Dropping the linear approximation and bounding $bb(E)[|d| T_0/(1+T_0)]$ directly gives $|G(F)|≤epsilon+sqrt(200J epsilon)/2$.

*Fine bound for equal weights.* Suppose $epsilon>0$. Put $u=epsilon^(1/4)$ and $D=sqrt(12H) J u^2$. For every head $|Z_0|≤D$. If $S_0≤2D$ then $T_0≤3D$, and Cauchy-Schwarz bounds the secant remainder by $sqrt(3D bb(E)(T_0 d^2) bb(E) Z_0^2)≲_H L^2 u^5$.
Otherwise $T_0≥D$ and $|d|≤sqrt(200H J epsilon/D)≲_H u$. Use the tangent identity
$ d/(1+T_0)=((1+2S_0)d-d T_0)/(1+S_0)^2+(d Z_0^2)/((1+T_0)(1+S_0)^2). $
The two linear coefficients have magnitude at most one and the remainder costs $O_(H)(u bb(E) Z_0^2)$. This proves the fine bound. For $epsilon=0$ the uniform estimate already suffices.

== Where the extra half power enters
The length cost in the secant remainder is the product of two different costs. The disagreement term adds over blocks and costs $sqrt(J)$ after taking a square root. Deviations in the added mass can move in the same direction on every block and cost $J$. The examples below use identical ordinary items to force exactly this alignment.

#next("8    Matching examples for one slot")
There are two leaders and $M=n-2$ equal ordinary items. Their total weight in a row is divided equally among them. For the three active heads take leader weights $1/2 ± d v_h$ and ordinary total $a t_h$, where
$ v=(1,-2,1), quad t=(1,2,3). $
Use neutral rows $(1/2,1/2,2a)$ for any further heads and for the initial student. To force a strict decision move $e/128$ from A to B in the student. Suppose $0<e≤1$. Choose
$ a=min{1,L sqrt(e)}/64, quad d=min{1,sqrt(L e/a)}/64. $
All scores are positive. Both leaders outrank each ordinary item. The full loss is the exact second difference
$ R_1=(4 d a^2)/(H(1+a)(1+2a)(1+3a)) ≥ (d a^2)/(6H). $

*All menus.* Put $z=a r/M$ for $r$ visible ordinary items. Then $z≤4a/(3L)$, $z^2≤e/2304$ and $z d^2≤e/3072$. With both leaders, summing the three active rows' discrepancies from the neutral row gives grouped errors proportional to $(1/2+d,1/2-d,-1)$ with factor $2z^2/((1+z)(1+2z)(1+3z))$. With one leader, the absolute summed difference on the ordinary group is at most $400(z d^2+z^2)$. Indeed, put $W=1/2+2z$, $y=t_h z$, $f=±d v_h+(t_h-2)z$ and use
$ W^2 y/(W+f)= y(W-f)+y f^2/(W+f). $
Here $W+f≥1/4$, $sum t_h v_h=0$, $sum t_(h)(t_h-2)=2$ and $sum t_h f_h^2=12d^2±4d z+4z^2$ (writing $f_h$ for $f$ in each head). The remainder after division by $W^2$ is at most $16z(16d^2+8z^2)$. With neither leader the laws coincide. The student tilt costs at most $3e/128$ TV on any menu, by direct normalization. Thus $e_m≤e$.

#next("8.1    The joint envelope")
The preceding family gives $R_1≳_H L^2 e^(5/4)$ for $e≤L^(-2)$ and $R_1≳_H min{1,sqrt(L e)}$ for $e≥L^(-2)$. The small constants in the choice of $a,d$ cover the transition where the minimum defining $d$ switches branches.

A second family supplies the missing $L e$ term. Use two heads with weights $(1/2+d,1/2-d,a)$ and $(1/2-d,1/2+d,3a)$, where $d=1/8$, $a=min{1,L e}/128$. Add neutral rows and use the same student tilt as before. When a leader is present, removing ordinary items changes a head's law by at most $8z$ in TV and the neutral law by at most $4z$. On leaders alone the mixture agrees exactly with the neutral law. Thus $e_m≤12z+3e/128≤e$. Full loss is $4 d a/(H(1+a)(1+3a))$. For one head, simply interchange the leader weights $1/2±e/16$ between teacher and student with the same ordinary total $1/8$. Normalization changes any menu by at most $e$, and full loss is at least $e/10$.

#thm[Corollary 4.][For $H≥3$ the one-slot worst loss, up to constants depending only on $H$, has the following four ranges.]
#align(center)[#tab(columns:(2fr,1fr,1.1fr),align:(left,center,center),
 banner[*Allowed TV*],banner[*Loss*],banner[*Loss / TV budget*],
 [$0<e≤L^(-4)$],[$L e$],[$L$],
 [$L^(-4)≤e≤L^(-2)$],[$L^2 e^(5/4)$],[$L^2 e^(1/4)$],
 [$L^(-2)≤e≤L^(-1)$],[$sqrt(L e)$],[$sqrt(L/e)$],
 [$L^(-1)≤e≤1$],[$1$],[$1/e$])]
At $e=L^(-2)$ the ratio grows like $L^(3/2)$ while the loss decays like $L^(-1/2)$. At fixed $L$, arbitrarily small tolerances eventually enter the linear range.

To check the table, below $L^(-2)$ the ratio of the two terms in the fine bound, second to first, is $L e^(1/4)$. They cross at $L^(-4)$. Above $L^(-2)$ the square-root bound beats the uniform power until the trivial bound takes over at $L^(-1)$. The two lower families attain the larger of the required terms in each range.


#next("9    Why extra slots help")
We now prove Theorem 2. An additional student winner gives a new comparison on a restricted menu. Enough such comparisons either force agreement between heads on the core or let us reconstruct how adding any block changes the normalizers. Both alternatives reduce the exponent.

Keep $A,B,U,C,J$ as before and assume $R_k>0$. Then some head prefers A to B in total weight. Testing $U$ gives $theta≥1/(2H)-epsilon$. We may suppose $epsilon≤1/(4H)$ since otherwise the asserted upper bounds follow by increasing their constants. Thus $b(B)≤4H b(A)$.

Choose $l=H-1$ if $k=H-1$ and $l=H$ if $k≥H$. Split all $k$ student winners into $l$ groups whose sizes differ by at most one. Each contains at least $k/(2l)$ items, each scoring at least $b(A)/k$. Use these groups and A as $l+1$ disjoint events.

#thm[Core convention.][In Sections 5–7 one can take the initial core set to be $T union Z$ instead of the disjoint difference $U$. Its size is still at most $2k$. Make this choice here so all the groups lie inside $C$.]

For any core event $F$ write $x_F=(a_(h)(F))/(a_(h)(C))$, $p_F=b(F)/b(C)$ and $D_F=max_h |x_F-p_F|$. Let $D=max(D_A,D_B)$. Each of our $l+1$ events $G$ has $p_G≥p_A/(2H)$.

== A comparison that tolerates small probabilities
For disjoint core events $F,G$ with $p_F≤c p_G$ and fixed $c$, we claim
$ D_F ≲_(H,c) D_G+sqrt(epsilon). $
Apply this first to B against A, then to A against each group of student winners. These pairs are disjoint even when a group cuts through B. It follows for every chosen $G$, including A, that $D≲_H D_G+sqrt(epsilon)$.

#next("9.1    Deleting one event")
*Proof of the comparison.* Put $y=x_G$, $q=p_G$, $a=x_(F union G)$ and $m_0=p_F+q$. If $q≤2D_G+epsilon$, then $a≤H(m_0+epsilon)$ in every head by the mean test, which proves the claim. Otherwise $y≥q/2$ and $a≤H(c+2)q$, so $y/a≥c_0=1/(2H(c+2))$. Use
$ y(a-m_0)^2/a = m_0^2(y/a-q/m_0)-m_(0)(y-q)
    +q(a-m_0)+(y-q)(a-m_0). $
The ratio is tested on $F union G$. The other two first moments are tested on $C$. Taking expectations and using $2|u v|≤c_0 u^2+v^2/c_0$ gives
$ c_0^2 bb(E)[(a-m_0)^2] ≤ 6 c_0 epsilon+ bb(E)[(y-q)^2]. $
The maximum squared deviation is at most $H$ times the mean square. Subtracting $y$ proves the comparison. $square$

== Building a test for each group
Index the $l+1$ chosen events by $j$ and write $y_j=x_(G_j)$, $q_j=p_(G_j)$, $D_j=D_(G_j)$. Each is a proper subset of $C$. Define
$ f_j=(1-q_j) (y_j-q_j)/(1-y_j), quad
 M_j=bb(E)[(y_j-q_j)^2/(1-y_j)]. $
For $i≠j$, test $G_i$ on $C$ and on $C without G_j$. It follows that $|bb(E)(y_i f_j)|≤2epsilon$. On the diagonal,
$ bb(E)(y_j f_j)=M_j+q_j bb(E)(y_j-q_j), quad M_j≥D_j^2/H. $
Even if $y_j$ is arbitrarily close to one, the same denominator occurs on the diagonal. In particular
$ |f_j|≤D_j+(y_j-q_j)^2/(1-y_j)≤D_j+H M_j. $
These identities explain the need to keep the same heads across menus.

#next("9.2    A dimension bound on disagreement")
*Small disagreement.* If $D≤C_H sqrt(epsilon)$ for a sufficiently large fixed constant, then $R_k≤2D$. Also
$ |G(F)|≤epsilon+D bb(E) |T_0-S_0| ≲_H L epsilon $
for $F=A,B$, by subtracting the common factor $1/(1+S_0)$ and using Section 7. This gives both desired bounds in this case.

*Large disagreement.* Otherwise, by comparison, every $D_j$ is at least a fixed multiple of $D$. Increase $C_H$ so that $M_j≥(8H+8)epsilon$ and $M_j>0$ for every group. Put $phi_j=f_j/(bb(E)(y_j f_j))$. The diagonal identities imply $max_h |phi_j|≲_H 1/D$. The matrix
$ W_(i j)=bb(E)(y_i phi_j) $
has diagonal one and off-diagonal magnitude at most $1/(2(H+1))$. Looking at a largest coordinate gives $norm(W z)_infinity≥norm(z)_infinity/2$. But $W$ factors through functions on $H$ heads. Thus $H+1$ groups are impossible, proving the square-root bound when $k≥H$.

With exactly $H$ groups the $phi_j$ form a basis of functions on the heads. For a remaining block put $g=1/(1+t)-1/(1+s)$. The core and addition tests give $|bb(E)(y_i g)|≤2epsilon$. Writing $g=sum_j z_j phi_j$ yields $norm(z)_infinity≤4epsilon$, hence
$ max_h |t-s|≤4 norm(g)_infinity≲_H epsilon/D. $
Sum over blocks and apply the common-factor subtraction again. This gives $|G(F)|≤epsilon+D bb(E)|T_0-S_0|≲_H L epsilon$ as required. $square$

*Independent check.* If the columns $y_i$ admitted a linear dependence, apply the test of a column with largest coefficient. Its diagonal contribution exceeds the sum of all possible cross terms. At equality of dimensions the same argument bounds the coefficients of any indicator of a single head expanded in the $y_i$ basis by $O_(H)(1/D)$. Testing $g$ against that expansion gives the same estimate without expanding $g$.

#next("9.3    Matching the many-slot bounds")
Padding a one-slot example with extremely heavy items would dilute the loss. Instead put several leaders on comparable scales. Take $e>0$, since identical rows settle $e=0$. In the constructions below the student initially ties the leaders. Relabel them to place the wrong items across the cutoff. Alternatively, a sufficiently small positive perturbation forces the desired choice, by continuity and the slack in the local error bounds.

*Exactly $H-1$ slots.* Put $H$ leaders of unit student weight above $M=n-H$ equal ordinary items. Each head gives its own leader weight two and every other leader weight one. The ordinary total is $a$ in the first head, $2a$ in the others and $a$ for the student. Choose $a=c min{1,L e}$ for a small absolute $c>0$. On any subset of leaders the teacher is uniform by permutation symmetry. With a leader present, ordinary mass is at most $2a m/M$ for each rule. Without leaders the rules coincide. This bounds all local errors by $4a m/M≤e/2$ for sufficiently small $c$. Full mass on leader one exceeds that on any other by
$ a/(H(H+1+a)(H+1+2a)). $
Have the student omit this leader. This proves the linear lower bound.

*At least $H$ slots.* Use two groups of $k$ leaders each. In two heads the per-item weights on the groups are $(1+d,1-d)$ and $(1-d,1+d)$. Ordinary totals are $a$ and $3a$ on $M=n-2k$ items. The student and any neutral heads use weights $(1,1)$ and total $2a$. Set $d=c sqrt(e)$, $a=c min{1,L sqrt(e)}$.
For any short menu containing a leader, the two active unnormalized vectors are $w±v$, centered at the student. Put $r=norm(v)_1/norm(w)_1≤d+a m/M≤3c sqrt(e)$. Averaging the normalized vectors cancels the first order, leaving TV at most $r^2/(1-r^2)$, by putting the fractions over a common denominator. With no leaders the laws agree. Choosing the second group loses
$ (4k d a)/(H(2k+a)(2k+3a)). $
This proves the claimed rate with constants depending on $H,k$.

#next("9.4    Shorter menus for large lists")
#thm[Proposition 5.][For $H≥2$ the upper bounds in Theorems 1 and 2 still hold for $n≥m≥3H+2$ and any $1≤k≤n$, with constants depending only on $H$. For $H=1$ it suffices that $m≥2$.]

*Small comparisons.* Put $b_0=max{H,floor(m/8)}$. The preceding proofs work for disjoint groups of equal size at most $b_0$, one drawn from $A$ and the other from $B$. To use Section 9 when comparing fewer than $H$ pairs, include enough other student winners to have $min{H,k}$ winners in the initial core. For a larger comparison use all local winners. Each winner scores at least the average student score of the local group from A. For positive full loss on this comparison, the two groups' total scores are comparable by the same two-group test. Thus Sections 9–9.2 apply whenever $k≥H-1$. The initial core has size at most $2b_0$. Take block capacity
$ q=floor((m-2b_0)/(H+2)) ≥ 1. $
Both $q$ and $b_0$ are at least a fixed positive multiple of $m$ for fixed $H$. Thus the block count is still $O_(H)(L)$. At two heads one can also use Section 3.

*Large comparisons.* Match $A$ bijectively with $B$ and partition the pairs into batches of $b_0$, with at most one shorter batch. We need only bound batches with positive full loss. For such a full batch $G$, let $F$ be its part from A. Apply Sections 9–9.2 with core exactly $G$ and $H$ groups of winners. The dimension argument needs only submenus of $G$. Thus, writing
$ d_(G)(h)=(a_(h)(F))/(a_(h)(G))-b(F)/b(G), $
we have $max_h |d_(G)(h)|≲_H sqrt(e_m)$ and $|bb(E) d_G|≤e_m$. Its full loss is at most $2 bb(E)[d_G P_(h)(G)]$ where $P_h$ is the full law of head $h$. The square-root bound already sums since the batches are disjoint. For the linear bound we must control the variation of their full masses together.

#next("9.5    Sharing one core across batches")
Subdivide every batch and the complement into nonempty blocks of size at most $q$, filling each part separately. There are $J=O_(H)(L)$ blocks, counting the rounding cost once per batch. Apply the determinant construction of Section 5 to all blocks with no prescribed initial items. The selected blocks form a nonempty core $C$. Mark as exceptional every batch meeting a selected block, together with the shorter batch if present. At most $H+2$ batches are exceptional. Use the small-comparison bounds separately on each of them.

For each remaining block let $t_j,s_j,T_0,S_0$ be as in Sections 5–7. In particular $P_(h)(j)=t_j/(1+T_0)$ and $Q(j)=s_j/(1+S_0)$. The variance estimate for a block uses just the core and one addition. Summing absolute errors before taking expectations gives
$ sum_j |P_(h)(j)-Q(j)| ≤ sum_j |t_j-s_j| + |T_0-S_0|. $
Indeed, after replacing each numerator, the denominator change costs at most $S_0 |T_0-S_0|/((1+T_0)(1+S_0))$. By Lemma 3 the expected right side is $O(J sqrt(e_m))$.

Every nonexceptional batch is a disjoint union of remaining blocks. Therefore, summing over the nonexceptional batches of positive loss,
$ sum_G bb(E)[d_G P_(h)(G)] ≤ e_m sum_G Q(G)
 + max_(G,h) |d_(G)(h)| sum_G bb(E) |P_(h)(G)-Q(G)| ≲_H L e_m. $
Together with the exceptional batches this proves both claims for large lists. For $k<H$ there is only a small comparison. For one head, summing the centered pairwise tests weighted by their full pair masses gives $2e_m$ directly. $square$

The proof leaves the minimal test length open. A menu of size one always agrees. Even all pairs can agree while larger menus differ, for instance with two reciprocal score vectors $(1,2,4)$ and $(1,1/2,1/4)$ with a uniform student. Choosing the middle item loses $1/14$ on the full menu. The working condition in Section 2 remains convenient for the lower bounds and the formal proof.

#next("10    Between one and many slots")
Here we consider the power of $L$ in a bound linear in $e_m$ at *fixed* $H,k$. Throughout this section $K=k+1$, $M=n-K$ and $M/m$ tends to infinity. Each family has $K$ leaders, identical ordinary positions and a student that omits a most favored leader instead of a least favored one. Any additional heads use the student law before tie breaking. A student perturbation of smaller order than the claimed local upper bound suffices. With tied leaders, the full loss is the spread of their probabilities. In Section 10.3 a heavier leader stays on both lists.

#thm[Proposition 6.][The optimal exponent is $3/2$ if $H≥ceil(3K/2)$, if $k=2$ and $H≥4$, or if $k=4$ and $H=7$. For the remaining cases with $k≥3$ and $k+2≤H<ceil(3K/2)$, the exponent lies between $4/3$ and $3/2$. These latter bounds leave a gap.]

*Duplicated leaders.* Use $2K$ heads, two for each leader. A head gives the designated leader weight $1+d$ and the rest weight one, where $d=sqrt(m/M)$. Each head has ordinary total 2, except the two designating the last leader, which have totals 1 and 3. The student has leader weights one and ordinary total $2/(1+d/K)$.

With leaders only, symmetry is exact. Write $z=r/M≤d^2$ for the fraction of ordinary items included. If $s≥1$ leaders are present, group the ordinary items into one coordinate. The derivative with respect to $z$ at zero is linear in each head's ordinary total. The two totals for each designation average to 2. The derivative therefore agrees up to $O_(K)(d^2)$ with that of the student, since the mean first-order change of each leader weight is $d/K$. The second derivatives are uniformly bounded. This gives TV $O_(K)(z d^2+z^2)$. At full length the spread is
$ d/(2K)(1/(K+d+1)-2/(K+d+2)+1/(K+d+3)), $
of order $d$. This proves sharpness. Using an uncorrected student total of 2 would leave a local error of order $z d$.

#next("10.1    Two slots and four heads")
For $K=3$ a smaller construction needs a third-order cancellation. Use $d=sqrt(m/M)$, $a=3d-4d^2/5-7d^3$ and $b=-2d+19d^2/5$. The final column specifies an ordinary total, divided evenly among the $M$ items.

#align(center)[#tab(columns:(1.25fr,1fr,1fr,1fr,1.4fr),align:(left,center,center,center,center),
  banner[*Rule*],banner[*C*],banner[*A*],banner[*B*],banner[*Ordinary*],
  [1],[$1+a$],[1],[1],[$13/10$],
  [2],[$1+b$],[1],[1],[$17/10$],
  [3],[$1+d$],[$1+3d$],[1],[$5/10$],
  [4],[$1+d$],[1],[$1+3d$],[$5/10$],
  [Student],[1],[1],[1],[$1-3d/8$])]
On leaders alone, A and B are symmetric. For C together with one or two others, let $s in {2,3}$ be the number present. Summing the difference between C and another present leader over the four heads gives
$ a/(s+a)+b/(s+b)-(1+d)(4d)/(s+4d)+(3+d)d/(s+d). $
For $s=2$ the last two terms combine to $-2d/(2+4d)+d/(2+d)$. For $s=3$ they give $-d/(3+4d)$. The first two orders vanish. The coefficient of $d^3$ is $(-7s^2+35s-42)/s^3$, zero for both possible sizes.

For clarity about the tail calculation, let $D_(h i)$ be the coefficient of $d$ in leader $i$ and $t_h$ the ordinary total. At $z=0$ the derivative of the ordinary mass is $t_h/s-d t_(h)(sum_(i in S) D_(h i))/s^2+O(d^2)$. For leader $i$ it is
$ -t_h/s^2 - d t_h/s^2 (D_(h i)-2/s sum_(j in S) D_(h j))+O(d^2). $
Here $S$ denotes the present leaders. Each column has $bb(E)(t_h D_(h i))=3/8$, and $bb(E) t_h=1$. Hence the student matches both derivatives up to $O(d^2)$. This gives TV $O(d^4)$ including all deletions. The full C-minus-A difference has slope $-192/(4 dot 14147)$ at zero. Make the student keep C. This proves the two-slot assertion.

#next("10.2    A lower bound with one spare head")
Use $K+1$ active heads. In $RR^(K+1)$ put $v=(1,2,0,…,0,-3)$, $U=I-(v v^top)/7$ and let $D$ consist of the first $K$ columns of $U$ with their row means over those columns subtracted. Set
$ t=2 bold(1)+U (1,…,1,-K)^top/(2K). $
This is a reflection since $v^top v=14$. It fixes the all-ones vector. Thus $D^top bold(1)=D^top t=0$, $D bold(1)=0$ and $D^top D=I-(bold(1) bold(1)^top)/K$. All entries of $t$ are positive by the Euclidean norm bound on its perturbation. The first, second and third entries are distinct.

Put $d=(m/M)^(2/3)$. Give leader $i$ weight $1+d D_(h i)$ and the ordinary items total $t_h$. Use student weights one on leaders and ordinary total two. For a subset of $s≥1$ leaders, let $D_S$ be the sum of its columns. In the normalized probability of an included leader $i$, the linear term averages to zero and the quadratic coefficient is
$ bb(E)[D_S^2]/s^3-bb(E)[D_i D_S]/s^2=0, $
by the Gram identity. Products of columns here are pointwise. For the tail derivative, Section 10.1 applies with $bb(E)(t_h D_(h i))=0$. Consequently the local errors are $O_(K)(d^3+z d^2+z^2)=O_(K)((m/M)^2)$. These Taylor estimates are uniform over finitely many leader masks, with denominators bounded away from zero near the origin.

Full leader differences are exactly linear in $d$, since each head's leader total equals $K$. Their vector of deviations from the mean is proportional to $d D^top w$ for $w_h=1/(K+t_h)$. The kernel of $D^top$ is spanned by $bold(1)$ and $t$. Strict convexity on three distinct values rules out $w$ in this span. Thus the spread is of order $d$, giving the ratio $Omega_(K)(L^(4/3))$. The next construction closes part of the gap by matching three moments.

#next("10.3    Three heads for two leaders")
Assume $K≥4$ and take $H_0=ceil(3K/2)$ active heads. Again use $d=sqrt(m/M)$. Partition the leaders into pairs with baseline weight $w_i=1$. If there is a singleton give it weight $4/3$. Put $s=sqrt(3/2)$ and $a=1/s$. Use disjoint rows for each group to form an $H_0 times K$ matrix $D$, zero outside the indicated blocks.
$ D_"pair"=1/2 mat(a+1,a-1;a-1,a+1;a,a), quad
 D_"single"=1/2 mat(s;s). $
For the first pair use ordinary totals $t_h=1,1,4$ in row order. For every other row use 2. The head weights are $w_(i)(1+d D_(h i))$. Student weights are $w_i$, with ordinary total $2(1-d s/H_0)$.

*Why this saves heads.* The columns sum to $s$ and have weighted sums $sum_h t_h D_(h i)=2s$. The second and third products satisfy
$ sum_h D_(h i) D_(h j) = bold(1)_(i=j)/w_i, quad
 sum_h D_(h i) D_(h j) D_(h l)=a bold(1)_(i=j=l)/w_i^2. $
These identities follow by multiplying the displayed entries. For a nonempty subset of leaders put $Y_h=sum_(i in S) w_i D_(h i)$ and $V=sum_(i in S)w_i$. For each included $i$ the sums of $D_(h i) Y_h^j$ for $j=0,1,2$ are $s,1,a$ respectively. Thus expanding $(1+d D_(h i))/(V+d Y_h)$ through degree three gives identical averages for all included $i$. Normalization makes the error $O_(K)(d^4)$. The same derivative computation as in Section 10.1, with $V$ in place of the count and with the baseline factor $w_i$, bounds the additional error by $O_(K)(z d^2+z^2)$.

At full length put $V=sum_i w_i$. The difference between a first-pair and another paired leader has derivative at zero
$ a/H_0 (1/(V+1)+(1/2)/(V+4)-(3/2)/(V+2))>0 $
by strict convexity. The singleton, if present, stays above both. Have the student omit a first-pair leader. This proves the paired case of Proposition 6. $square$


#next("10.4    A limit of the four-head construction")
Why does Section 10.1 single out two slots? Here is an obstruction within its symmetric template. Let $q=K-1≥3$ and take $q+2$ heads. Two heads change only the special leader C, by amounts $A,B$. Each remaining head changes C by $V$ and its own other leader by $d$. All baseline leader weights and all student leader weights are one. Assume the increments have expansions through degree three in $d$, with first coefficients $x,y,v$ for $A,B,V$ respectively.

When C and $s-1$ others are present, the sum of C's advantage over any one of these others is exactly
$ A/(s+A)+B/(s+B)+(q V)/(s+V) - (s d(1+V))/((s+V)(s+V+d)). $
The last term combines the $s-1$ heads whose own other leader is present. Agreement to $O(d^4)$ forces each of the first three coefficients to vanish for $s=2,…,K$. After multiplication by $s$, the order-$j$ coefficient is a polynomial in $1/s$ of degree at most $j-1$. There are at least three distinct sizes. Reading the highest coefficients gives
$ x+y+q v=1, quad x^2+y^2+q v^2=1+2v, $
$ x^3+y^3+q v^3=1+3v+3v^2. $
Substituting $y=1-q v-x$ and eliminating $x^2$ gives
$ v^2(q+1)(q+2)(q v-3)=0. $
If $q v=3$, then $x+y=-2$ but $x^2+y^2=1-v<1$, impossible. Hence $v=0$ and the first two coefficients $x,y$ are 0 and 1 in some order.

Only a distinct unit perturbation per leader and one neutral head remain at first order. With fixed ordinary totals, the one-leader menus at $z$ of order $d^2$ force the same ordinary total for all perturbed heads, since their $z d$ terms must match a common student. The full ranking difference then has zero slope. This rules out the template for obtaining the desired order-$d$ loss. It leaves unrestricted tables open.

#next("10.5    Seven heads and four slots")
Let $K=5$ and take seven active heads. Let $P$ be the orthogonal projection that subtracts the mean coordinate. To define the matrix $D$, write
$ P x=(z+r+p,z+r-p,z-r+q,z-r-q,-4z)^top. $
In this section $z$ is a coordinate. Use $rho$ for the visible fraction of ordinary items. Set $c=21/10$. In row order, with each sign producing a separate row, set
$ D x=(z+(4r)/3±sqrt(c) p, z-(4r)/3±sqrt(c) q,
 z±sqrt(29/45) r,-6z)^top. $
The ordinary totals are $t=(1,1,1,1,4,4,2)^top$. Use student leader scores one and ordinary total 2. With $e_5$ the fifth coordinate vector, put
$ B=(D e_5 e_5^top P)/24, quad
 a_(h i)=1+d D_(h i)+d^2 B_(h i), quad d=sqrt(m/M). $
The scores are positive for small $d$. Both $D$ and $B$ have zero row and column sums and $D^top t=0$. Direct expansion gives
$ D^top D=c P, quad sum_h (D x)_h^3
 = c(4/3 sum_i y_i^3-z norm(y)^2), quad y=P x. $

*Cancellation on every leader mask.* Take $x$ to be the indicator of $s≥1$ included leaders. Write $u=e_i-e_j$ for two of them. Both $y_i$ and $y_j$ equal $1-s/5$. In the difference of their normalized probabilities, the first-order terms sum to zero. The quadratic terms also vanish since $u^top P x=0$. Differentiate the cubic identity along $u$ and divide by three to obtain
$ sum_h (D u)_h (D x)_h^2 = c u_5 s (1-s/5)/12. $
The cross term $u^top (D^top B+B^top D)x$ is $c u_5(1-s/5)/12$. Dividing these two expressions by $s^3$ and $s^2$ gives equal terms with opposite signs in the cubic coefficient.

#next("10.6    Checking the seven-head gap")
For a direct check, put $U=D u$, $W=B u$, $Y=D x$, $Z=B x$. On leaders only, the unaveraged probability difference expands as
$ sum_h (d U_h+d^2 W_h)/(s+d Y_h+d^2 Z_h)
 = d/s sum_h U_h + d^2 sum_h (W_h/s-(U_h Y_h)/s^2) $
$ quad + d^3 sum_h ((U_h Y_h^2)/s^3-(U_h Z_h+W_h Y_h)/s^2)+O(d^4). $
All three coefficients vanish. Since the probabilities sum to one, each included leader has error $O(d^4)$ from the uniform law on this mask. The same tail differentiation as in Section 10.1 contributes $O(rho d^2+rho^2)$ because the totals average to two and $D^top t=0$. Here $rho≤d^2$, so TV is $O(d^4)$ on every short menu. The ordinary-only case is exact.

At full length all denominators are $5+t_h$. For $u=e_i-e_5$ with $i≤4$, the coordinate $z$ is $1/4$. Within each pair of rows the signs cancel. Thus the derivative at zero of the probability of $i$ minus that of 5 is
$ 1/(4 dot 7)(4/6+2/9-6/7)=1/882. $
For sufficiently small $d$, the fifth leader is the least favored. Make the student omit the first leader and keep the fifth. This proves the additional case of Proposition 6.

== How to verify the identities
Each row pair has the form $a±sqrt(b) f$. Its sum of squares is $2(a^2+b f^2)$ and its sum of cubes is $2(a^3+3a b f^2)$. Only rational coefficients remain. The companion check evaluates all 31 nonempty leader masks and all 240 ordered comparisons, including self-comparisons. Independent symbolic checks of the two forms and the slope are in Lean. This example uses an asymmetric fifth coordinate, beyond the template of Section 10.4.

#next("11    When short calibration suffices")
Theorems 1 and 2 apply to a fixed query. A long-context model may first compute every score, then mask all but the selected positions. Short inputs fed into the model from scratch generally change those scores. Even with frozen scores, a small sample of menus leaves most of the hypothesis unchecked.

== Two margin tests
Let $i$ be the lowest scoring selected item and $j$ the highest excluded item under $b$. If
$ b_j/(b_i+b_j)+e_m ≤ 1/(2H), $
every head weakly prefers every selected item to every excluded one. Indeed, a head favoring an excluded item would contribute more than $1/(2H)$ to that item on the corresponding pair. Thus $R_k=0$. The pair tests alone suffice here.

For a second test let $gamma=(b_i-b_j)/b([n])$ and $J=(4(H+2)+1)L$. If $R_k>0$, Section 7 yields
$ R_k ≤ 2(1+17J+25J^(3/2))e_m - gamma/(1+J). $
Indeed $p_B-p_A≥gamma$ and the expected full probability of the core is at least $1/(1+J)$. Both tests are conservative. The second can be vacuous at practical lengths.

== From an average loss to a guarantee
Suppose a distribution on short menus gives each nonempty menu of size at most $m$ probability at least $rho>0$. If the mean forward KL divergence is $eta$, Pinsker's inequality gives $e_m≤sqrt(eta/(2rho))$. The smallest sampling probability can be extremely small. In Section 1, place all but $delta$ of the sampling mass on ordinary-only menus and distribute the rest over every short menu. The mean KL tends to zero with $delta$ while the full ranking loss is fixed.

#thm[Implication.][For arbitrary fixed head probabilities, the uniform and square-root arguments in Sections 5–7 still work with weighted expectations. If all weights are at least $lambda>0$, the conversion from a mean to a headwise bound costs at most $1/lambda$. This extends the fine and many-slot upper bounds with weight-dependent constants. We make no matching lower claim for prescribed unequal weights.]

#next("11.1    What full calibration buys")
Suppose the selector sees the attention distribution of each head separately on short menus. With a fixed anchor $o$ in each menu, its ratio for $i$ and $o$ equals $a_(h i)/a_(h o)$. Normalizing all ratios within each head and then averaging recovers $P$ exactly. This is the usual Luce odds identity. It needs all keys, consistent head labels and a numerically usable anchor. A very small anchor probability can make rounded observations unreliable.

An alternative is to store $w_(h)(S)=(a_(h)(S))/(a_(h)([n]))$ for each head. Multiplying its restricted distribution by this weight before averaging recovers the full teacher on $S$, up to a common normalization if one wants a conditional distribution. In general,
$ P_(S)(i)=1/H sum_h (P_(h)(i))/(w_(h)(S)), quad
 P(i)/P(S)=(sum_h P_(h)(i))/(sum_h w_(h)(S)), $
where $P_h$ denotes a full head law. These targets can differ substantially. Obtaining these weights also requires full normalizers or estimates of them.

== Coverage and answers
Keeping a common list $Z$ and renormalizing each head on it changes the average of the head outputs by at most $2V(1-P(Z))$ in norm if all value vectors have norm at most $V$. This follows by splitting each head into its kept and discarded conditional means. Here
$ 1-P(Z)=1-P(T)+R_k. $
Even a perfect selector pays the first term. Value directions may cancel, and the output projection, residual stream and later layers can change the effect on a token decision. For concatenated heads a direct bound before projection in Euclidean norm is $2V sqrt(sum_h (1-P_(h)(Z))^2)$. Neither inequality guarantees a change in accuracy.

*Operational use.* A coverage tolerance can be certified when the fixed-score tests and the numerical bound suffice. Otherwise a length-specific check is needed to justify transfer empirically. Short training can still perform well. A coverage certificate for one layer says little about a model in which earlier layers also change.

#next("11.2    A bound using observed concentration")
There is a simple way to check whether the rough interpolation bound is already useful. In Section 3 let $beta_h$ be the full mass of the top $m$ items of head $h$, and write
$ B_(d)(J)=sum_(j=0)^(min(d,J)) binom(J,j) 2^j. $
Each cleared short-menu value has magnitude at most $e_m product_h beta_h$. Hence
$ R_k≤2 B_(d)(J) e_m product_h beta_h. $
This uses the original length condition and $H≥2$. If every head's largest score is at most $c_h$ times its smallest, then $beta_h≤c_h/L$. Since $d=H-1$, this gives $R_k≲_H e_m (product_h c_h)/L$. The lower examples rely on increasingly concentrated leaders. In a dense model one can compute the $beta_h$ on a calibration sample, paying for full scores there.

== A targeted average
For the same block partition, fix the two sets under comparison and retain their symmetric difference $U$. At each level $j=0,…,min(d,J)$ average the forward KL over all menus obtained by adding exactly $j$ blocks to $U$. Denote the largest of these level means by $eta_*$. Then
$ R_k≤2 B_(d)(J) sqrt(eta_* / 2) product_h beta_h. $
Indeed, when the alternating coefficient on a uniformly chosen collection of $j$ blocks is expanded, each subcollection of a specified size is uniform at that level. The triangle inequality and Jensen's inequality applied to Pinsker's bound now replace the maximum error by $sqrt(eta_* / 2)$.

The comparison sets must be fixed before evaluating this targeted average. Applying it to the optimum requires knowing the relevant competitors or certifying all possible ones. It is mainly an audit for given lists. The unconditioned average over randomly cropped text used in training has no such interpretation.

#next("12    Two experiments with different questions")
*Fixed rows.* Take the final query in each of six layers of Pythia-14M [10] on three 256-token book excerpts and three synthetic sequences. For each row fit a separate vector of 256 free logits to the mean of the restricted head laws. Split each of 32 random permutations into disjoint menus and minimize mean forward KL on their union. Test on eight fresh permutations. The two menu sizes use the same permutations. The held-out menus come from the same query.

#align(center)[#small[#tab(columns:(1.05fr,.5fr,1fr,1fr,1fr,.85fr),align:(left,right,right,right,right,right),
 banner[*Input*],banner[$m$],banner[*Held TV*],banner[*Full TV*],banner[*Loss @ 8*],banner[*Flips*],
 [Book],[16],[.1403],[.3299],[.0463],[10/18],
 [Book],[64],[.1289],[.1673],[.0120],[3/18],
 [Random],[16],[.1413],[.2665],[.0223],[8/18],
 [Random],[64],[.1133],[.1344],[.0094],[2/18])]]
Held TV averages over test menus. Flips count changes of the top item. Extending the L-BFGS iteration caps (450 on books, 270 on synthetic inputs) to 20,000 increased convergence flags from 33 to 71 out of 72. It left all four mean ranking losses unchanged to eight decimals. The table uses the extended fits. One fit still lacked a convergence flag. The maximum gradient magnitude over all extended fits was below $2.62 times 10^(-7)$. An independent attention implementation on the same token IDs differed in individual probabilities by at most $0.000372$.

These are descriptive tests. The menus sample only one size at a time. Four heads and eight slots require $m≥40$ in Theorem 1. Both sizes pass the reduced threshold $m≥14$ of Proposition 5. Neither length gives an observed maximum over menus. Free logits for a single row do not predict scores on a new query.

*Generalization.* We therefore also fit one scoring function across queries and test it on held-out books. We vary the model, length and training signal. The selector receives no teacher probabilities at deployment. To isolate selection, every method sees the same dense prefix of layers. We rescore just the final query in the final layer.

#next("12.1    Replaying a shared shortlist")
We use the eager attention implementation in Transformers 4.49.0 for Pythia-14M (four heads) and SmolLM2-135M (nine) [10, 11]. For each length $n=256,1024$ we set $m=n/8$, $k=n/32$. The training pool contains eight disjoint excerpts from each of six Project Gutenberg books [12]. We test on four excerpts from each of six other books. The split concerns selector training. Pretraining overlap is unknown.

The selector scores all keys by a linear function of 39 features. These include distance, first and last position flags, token equality, and statistics and coordinates of a normalized 16-coordinate slice of the final block input, including interactions with the query. The objective is mean forward KL plus $0.001$ times squared coefficient norm. All fits start at zero and use the same 200-iteration cap with no hyperparameter sweep. All converged. Seeds 71 and 202 vary the random subsets. Deterministic methods repeat exactly.

#small[#tab(columns:(.92fr,3.6fr),align:left,
 banner[*Selector*],banner[*Training or test change*],
 [Short],[Recompute the last $m$ tokens of each excerpt with ordinary positions.],
 [Jump],[Use the same tokens. Add $n-m$ to positions in their second half.],
 [Compress],[Use Short and divide position distances by eight at test time.],
 [Long],[Use the complete rows of all 48 training queries.],
 [Sample],[Use six uniformly sampled complete rows without replacement.],
 [Fixed],[Use $m-1$ random keys and the query from each frozen long row. Renormalize each head on that subset.],
 [Corrected],[Use the same subsets and weight by head mass as in Section 11.1.],
 [Anchor],[Recover the full target from short subsets sharing the query as anchor.])]

We also keep the latest $k$ keys (Recent), the first and latest $k-1$ (Sink), or the teacher's top $k$ (Oracle). We renormalize each head on the common list and replay the projection, residuals, feed-forward block and vocabulary head. The dense replay matched the last hidden vector to within $2.29 times 10^(-5)$ per coordinate.


#next("12.2    Coverage and next-token results")
The table averages the four model-length cells equally. Each cell has 24 book queries and two seed records per query. The effective number of distinct model-length-query combinations is 96. Loss and mass refer to the full teacher. Output is relative Euclidean error in the projected attention output. NLL is negative log probability of the actual next token in nats. Hit is its top-one accuracy.

#small[#tab(columns:(1.28fr,.83fr,.83fr,.83fr,.83fr,.83fr),align:(left,right,right,right,right,right),
 banner[*Rule*],banner[*Loss*],banner[*Mass*],banner[*Output*],banner[*NLL*],banner[*Hit*],
 [Short],[.1283],[.7241],[.2684],[3.5547],[.3333],
 [Jump],[.1047],[.7477],[.2229],[3.5524],[.3229],
 [Compress],[.1407],[.7117],[.2735],[3.5550],[.3333],
 [Long],[.1085],[.7439],[.2173],[3.5545],[.3125],
 [Sample],[.1405],[.7119],[.2591],[3.5686],[.3125],
 [Fixed],[.1292],[.7232],[.2462],[3.5655],[.3177],
 [Corrected],[.1301],[.7223],[.2494],[3.5635],[.3125],
 [Anchor],[.1085],[.7439],[.2173],[3.5545],[.3125],
 [Recent],[.3356],[.5169],[.4694],[3.5330],[.3333],
 [Sink],[.1582],[.6943],[.2529],[3.5551],[.3333],
 [Oracle],[0],[.8525],[.1112],[3.5023],[.3333],
 [Dense],[—],[1],[0],[3.5102],[.3333])]

Recent kept far less mass but had lower mean NLL than any learned rule. Even Oracle increased NLL relative to Short on 36 of the 96 distinct book cases. Oracle and Short had identical hit indicators on all 96 cases. Corrected reduced mean full TV from .5420 for Fixed to .4409 while ranking loss increased slightly. Anchor reconstructed each full target to within $2.23 times 10^(-16)$ per entry and matched Long's ranking losses in every book case.

#next("12.3    Where the averages break down")
#small[#tab(columns:(1.4fr, .83fr,.83fr,.83fr,.83fr),align:(left,right,right,right,right),
 banner[*Loss*],banner[*Short*],banner[*Jump*],banner[*Long*],banner[*Sample*],
 [Pythia 256],[.2803],[.1892],[.2189],[.2730],
 [Pythia 1024],[.1150],[.1109],[.0960],[.1575],
 [Smol 256],[.0464],[.0471],[.0454],[.0519],
 [Smol 1024],[.0716],[.0718],[.0739],[.0797])]

Jump gained 2.36 percentage points of retained mass over Short on average. Pythia at 256 tokens contributed 2.28 points to this mean. Omitting that cell leaves a mean gain of 0.11 points over the other three. Leaving out one of the six test books at a time gave gains of 1.64 to 3.00 points. The largest drop in coverage relative to Short was 27.81 points on Pythia's first 256-token excerpt of book 120.

*Paired outcomes.* We verified identical records across seeds for Short, Jump and Oracle before counting each case once. Of the 36 cases in which Jump kept more mass, 15 assigned a lower probability to the correct next token. Jump lost one correct top prediction and gained none. The table compares Jump with Short using a tolerance of $10^(-7)$ for both quantities.

#small[#tab(columns:(1.3fr,1fr,1fr,1fr,.65fr),align:(left,right,right,right,right),
 banner[*Mass*],banner[*Lower NLL*],banner[*Tied NLL*],banner[*Higher NLL*],banner[*Total*],
 [Higher],[21],[0],[15],[36],
 [Tied],[0],[23],[0],[23],
 [Lower],[18],[0],[19],[37],
 [Total],[39],[23],[34],[96])]

On training queries, mean TV between a recomputed short target and the same suffix restricted from the long row was .3496. Mean TV between a frozen subset target and the full average conditioned on that subset was .2376. Head-mass correction eliminated this second discrepancy numerically. It does not address the first.

== A small answer check
We inserted a red or blue secret at one eighth of the context, a conflicting color halfway through, and the secret prompt at the end. Each color is one token under both tokenizers. On 12 edited queries per cell, Short, Jump, Long and Oracle all gave 35.4% exact top-one accuracy and 64.6% forced choice between the colors. Dense scored 37.5% and 66.7% respectively. Colors are balanced within books. Earlier layers still see the entire input. These observations give little evidence about multi-layer retrieval or long-form question answering.

#next("12.4    Budgets and fallback decisions")
In 33 of 96 book cases, Short's logit gap between ranks $k$ and #box[$k+1$] was below .02. Switching to Sink in these cases raised overall loss from .1283 to .1400. Low-gap records actually had slightly lower initial mean loss than the rest (.1246 versus .1303). The gap did help allocate *additional* slots here.

#small[#tab(columns:(1.45fr,.6fr,.8fr,.85fr,.85fr,.8fr),align:(left,right,right,right,right,right),
 banner[*Rule*],banner[*Keys*],banner[*Mass*],banner[*Output*],banner[*NLL*],banner[*Hit*],
 [Short],[20],[.7241],[.2684],[3.5547],[.3333],
 [Random extra],[29],[.7433],[.2506],[3.5543],[.3346],
 [Low-gap extra],[29],[.7511],[.2402],[3.5517],[.3333],
 [Always double],[40],[.7887],[.1951],[3.5409],[.3438])]

Extra means doubling $k$. Random extra is the exact expectation under uniform selection of the same number of queries in each model-length-seed cell. Relative to this control, the gap rule gained mass in every cell and worsened NLL in both Smol cells. The .02 threshold is exploratory. No threshold sweep or independent confirmation was performed.

== What was paid
Short, Jump and Sample each fit on $48m=6n$ keys, while Long and Anchor use $48n$. The former equality matches training entries only. Sample runs six long forwards. Fixed, Corrected and Anchor use long states for all 48 queries here. Anchor visits $n-1+ceil((n-1)/(m-1))$ keys per row counting repetitions. Short and Jump recompute 48 short inputs.

For the eight runs, mean measured training forward times per run were 6.08 s for Short, 6.01 s for Jump, 50.68 s for Long and 6.30 s for the sampled subset timed inside Long. The complete simulation took 828 s on a CPU with two tensor threads. All learned rules read every key at inference. The replay computes dense attention for reference and processes several masks in one batch. These times establish no end-to-end inference saving.


#next("13    Relation to choice theory")
*Hidden winners.* Chierichetti et al. [1, Theorems 1–3] construct an independent random utility model (RUM) that agrees with uniform choice on every menu of size at most $m$ but gives a special item winning probability of order $m^(-2)$ even on much larger menus. Their upper bound matches this scale asymptotically for fixed $m$ under exact uniformity. Their integer-weight extension restricts the total weight of tested menus. This establishes a fundamental obstruction to unrestricted extrapolation. Finite Luce mixtures are RUMs by first sampling a head, then drawing a Luce ranking. The fixed bound on the number of heads changes the problem.

*Approximation from short menus.* In [2, Observation 7 and Theorem 8], approximating the Boolean AND function allows one to estimate a winner probability from smaller menus. Comparing two RUMs by this route incurs, for an approximation of error $eta$ and degree $d≤m-1$, a bound of the form
$ 2eta+e_m sum_(j=0)^d binom(n-1,j) |a_j| $
for one winner, with $a_j$ the common coefficient at degree $j$. The quoted polynomial has degree on at least the square-root scale in $n log(1/eta)$ and an exponential coefficient bound in $n log(1/eta)/d$. This leaves open a fixed-$m$ estimate linear in an arbitrarily small $e_m$. Section 3 exploits rational structure instead.

*Two components.* Exact learning of uniform two-component mixtures [13] and generic identification and learning under additional conditions [6, Theorems 1.1 and 1.3] are related foundations. Tang uses information on full and leave-one-out menus. A related cleared two-head comparison against one component occurs in [14, Proposition 3]. We use only elementary denominator clearing and finite differences for the two-head upper bound. The difficult step is to control the amplification without paying another power of length per additional head.

#next("13.1    Why identification does not settle the rate")
Suleymanov [3, Section 2 and Theorem 1] identifies a mixture with a known number of types for generic utilities and every positive mixing vector. With $H$ types, the design uses $H$ base items, singleton extensions from a pool, and at least $H$ nonsingleton extensions. For example, choose a sufficiently large pool and $H$ pairs. Our original menu budget includes such a design.

Proposition 1 gives the generic separation of reciprocal directions. Section 5 uses the row space of a matrix of observed base probabilities, with factorization $W "diag"(alpha) D$, to recover the utilities and weights. Proposition 2 addresses sharpness of the observation design and Proposition 3 gives a generic rank formula.

Here the analogous matrix for a single student has rank one. With $p$ observed columns, the teacher matrix differs from it by at most $2 sqrt(p) e_m$ in Frobenius norm, since each column is a restricted probability vector with difference of $ell_1$ norm at most $2e_m$. The smaller singular values can all approach zero. In particular the exact recovery statement supplies no uniform inverse bound at the very points we need. Our proof permits identical components throughout.

*Parameter stability.* Hu [4, Theorem 2.2] assumes identifiability at a specified size and derives a positive power of the error in moment observations for parameter recovery. Small changes in aggregate probabilities need not translate linearly to changes in the components. Opposite first-order perturbations of two equal components cancel on every menu. We work directly with the aggregate decision. Hu et al. [15] also study learning and pricing. The available abstract of [15] and the conference summary of [16] on evaluating single MNL rules are useful context. We have not verified those two full texts.

*Attention.* Aggregated head targets and indexer distillation are established techniques [7]. Position jumps and inference compression have been tested at much larger scales [8]. The head-tail output identity is standard and has been developed into truncation bounds [9]. Our experiments use small controls for target mismatch. They do not replicate those systems.

#next("14    Verification and limits")
#thm[Scope of the result.][The optimal power for a bound uniform in the list size is settled in the stated model. At fixed $k$, Sections 9 and 10 settle every list size for $H≤4$. For $H=5$ and $k=3$ we have only the interval $[4/3,3/2]$. No numerical estimate of an exponent is used as proof.]

== Machine-checked results
In Lean 4, #text(fill:tide)[Menu.power] bounds squared positive excess by a constant depending on head count times $L^3 e^2$. It starts with finite sets, strictly positive scores and the half-$ell_1$ test on every short menu. It accepts any student maximizer and any competing list of the same size. It uses the length condition of Section 2 and the pivot argument of Section 5.

The converse #text(fill:tide)[Menu.Example.scaled] constructs a table with $h+3$ heads and $n=m D^2+2$ for arbitrary integers $m≥1$, $D≥8$, $h≥0$. Every short menu has TV at most a positive $e=1600/(D^4(h+3))$, and a maximizing teacher list beats a maximizing student list by at least $e D^3/9600$. This uses a student tie and one slot. Since $D^2≤L≤D^2+2$, no smaller uniform exponent can hold. Strict tie breaking by perturbation follows analytically. The construction in Section 8 gives a direct strict version.

Separate files check the two-head extrapolation inequality, the fine and square-root estimates from moment bounds, several diagonal and dimension arguments, batch summation, the paired example's moments, the algebraic obstruction in Section 10.4 and the identities for seven heads. The sharpened envelopes, range extension, remaining constructions and empirical interpretations still rely in part on the written arguments.

== Provenance
The starting examples, question and pilot design grew out of an earlier project note. AI assistance was used for mathematical research, code, verification and writing. The companion archive contains the English source, checks, measured results and reproduction instructions. No external peer review is implied.


#next[References and resources]
#set text(size:11.3pt)
#let ref(n,who,url,title,where)=block(above:9pt,below:9pt)[\[#n\] #who #link(url)[#title]. #where]
#ref(1,[F. Chierichetti, M. Giacchini, R. Kumar, A. Panconesi and A. Tomkins.],"https://doi.org/10.1093/pnasnexus/pgag122",[User choice, hidden gems, and the quadratic horizon],[PNAS Nexus, 2026.])
#ref(2,[F. Chierichetti, M. Giacchini, R. Kumar, A. Panconesi and A. Tomkins.],"https://papers.nips.cc/paper_files/paper/2024/file/bf2a5ce85aea9ff40d9bf8b2c2561cae-Paper-Conference.pdf",[Tight Bounds for Learning RUMs from Small Slates],[NeurIPS, 2024.])
#ref(3,[E. Suleymanov.],"https://arxiv.org/abs/2612.24954v1",[Generic Identification of Finite Luce Mixtures from Menu Variation],[arXiv 2612.24954, 15 December 2026.])
#ref(4,[Y. Hu.],"https://dspace.mit.edu/handle/1721.1/150428",[Learning Mixed Multinomial Logit Models],[PhD thesis, MIT, 2022.])
#ref(5,[B. Awerbuch and R. D. Kleinberg.],"https://www.cs.cornell.edu/~rdk/papers/OLSP.pdf",[Adaptive Routing with End-to-End Feedback: Distributed Learning and Geometric Approaches],[STOC, 2004.])
#ref(6,[W. Tang.],"https://arxiv.org/abs/2007.00204",[Learning an arbitrary mixture of two multinomial logits],[arXiv 2007.00204, 2020.])
#ref(7,[DeepSeek-AI.],"https://arxiv.org/abs/2512.02556",[DeepSeek-V3.2: Pushing the Frontier of Open Large Language Models],[arXiv 2512.02556, 2025.])
#ref(8,[F. Dai, H. Quan and K. Taha.],"https://arxiv.org/abs/2611.29664",[Position-Skipped Distillation of Sparse-Attention Indexers: Train Short, Serve Long],[arXiv 2611.29664, 2026.])
#ref(9,[G. Tzachristas et al.],"https://arxiv.org/abs/2512.07647",[A Mathematical Theory of Top-$k$ Sparse Attention via Total Variation Distance],[arXiv 2512.07647, 2025.])


#ref(10,[EleutherAI.],"https://huggingface.co/EleutherAI/pythia-14m",[Pythia-14M],[Model weights, configuration and tokenizer.])
#ref(11,[Hugging Face.],"https://huggingface.co/HuggingFaceTB/SmolLM2-135M",[SmolLM2-135M],[Model weights, configuration and tokenizer.])
#ref(12,[Project Gutenberg.],"https://www.gutenberg.org/",[Electronic books],[Training IDs 11, 1342, 1661, 35, 84 and 74. Test IDs 98, 120, 2701, 174, 1260 and 1400. The companion code gives file locations and checksums.])
#ref(13,[F. Chierichetti, R. Kumar and A. Tomkins.],"https://proceedings.mlr.press/v80/chierichetti18a.html",[Learning a Mixture of Two Multinomial Logits],[ICML, 2018.])
#ref(14,[E. Suleymanov.],"https://arxiv.org/abs/2603.27868",[A Revealed Preference Framework for AI Alignment],[arXiv 2603.27868, 2026.])
#ref(15,[Y. Hu, L. Liu, D. Simchi-Levi and Z. Yan.],"https://doi.org/10.1287/mnsc.2022.03792",[Learning Mixed Multinomial Logits with Provable Guarantees and Its Applications in Multiproduct Pricing],[Management Science, 2025.])
#ref(16,[F. Chierichetti et al.],"https://neurips.cc/virtual/2026/poster/149458",[Beyond the Full Slate: Evaluating MNL Algorithms on All Slates],[NeurIPS, 2026.])

== Reuse
The page design adapts the Typst source of #link("https://github.com/Myles-Li/bounded-training-targets/blob/main/paper.typ")[How much can a training target reveal about a hidden permutation?] (bounded-training-targets, v1.0.1). The running titles, text, mathematics and tables have been changed. The design and this article are available under #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0]. See the accompanying notices for software and third-party materials.
