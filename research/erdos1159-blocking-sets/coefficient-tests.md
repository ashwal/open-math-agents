# Finite-field coefficient tests for a blocking set

For a set $S$ in $\mathrm{PG}(2,q)$ choose one nonzero vector $p$ for each selected point and form the homogeneous incidence product

$$
H(X,Y,Z)=\prod_{p\in S}(p_0X+p_1Y+p_2Z).
$$

A blocking set makes this product vanish at every covector over the field. If $|S|=k$, every coefficient $[X^aY^bZ^c]H$ with $a+b+c=k$ and $a,b,c<q$ is zero by the Combinatorial Nullstellensatz. Lean proves this implication over every finite field. The two-variable affine chart version isolates the column multiplicities in the size 23–25 exclusions. Vanishing ideals of finite projective spaces and their normal forms are classical. [Homogeneous certificate](ProjectiveGrid.lean) · [Affine certificate](GridCertificate.lean) · [Beelen, Datta and Ghorpade](https://arxiv.org/abs/1801.09139)

At $q=13$ and $k=26$ there are 66 such monomials. Their complementary exponents sum to ten. These coefficients alone can vanish for a set that misses lines. Consider the 26 points $(a:1:0),(a:0:1)$ with $a\in\mathbf F_{13}$. They occupy two lines with their common point deleted, so the other 12 lines through that point are empty. The incidence product is

$$
(Y^{13}-YX^{12})(Z^{13}-ZX^{12}).
$$

Every monomial has an exponent at least 13, although at $(0,1,1)$ the product equals one. This example has two 13-secants. The vanishing conditions extend through size 36; their strength for a cap-four candidate depends on the other geometric constraints.
