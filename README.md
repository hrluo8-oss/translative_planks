# Random directions and the translative plank conjecture

**After seeing every direction, can we translate the planks to cover the unit ball?**
Fix $d\ge 3$ and choose $n$ unit normals independently and uniformly on
$S^{d-1}$. We prove that for some $c_d>0$ and all sufficiently large $n$,
planks of width $c_d\log n/n$ fail to cover the closed unit ball with
probability at least $1-1/n^2$. The total width grows like $\log n$.

The Palomar target is **`random_planks_no_translative_cover`**.
[Challenge.lean](Challenge.lean) gives the complete statement using Mathlib
real numbers. [Solution.lean](Solution.lean) proves it without importing
the challenge. The statement is a consequence of Theorem 3 of the project
manuscript. The formal proof uses a separate counting argument.

## The event

For an integer $K=K(d)>0$ put $r=\lfloor\log_2 n\rfloor/(Kn)$. Given unit
normals $u_1,\ldots,u_n$, success means

$$
\forall a\in\mathbb R^n\quad \exists x\in\mathbb R^d\quad
\|x\|\le 1 \quad\text{and}\quad
|\langle u_i,x\rangle-a_i|>r\quad\text{for every }i.
$$

The $i$th closed plank consists of points satisfying the reverse weak
inequality. Its **full width is $2r$**. Every translation corresponds to
some value of $a_i$. All the offsets may depend on the entire sample.
One point $x$ must miss all the planks, and it may depend on the offsets.

For $n\ge 2$, $2\lfloor\log_2 n\rfloor\ge\log_2 n$. Thus decreasing the
width to $c_d\log n/n$ with $c_d=1/(K\log 2)$ gives the opening statement
with natural logarithms.

## How the probability is represented

Let $A=\{y\in\mathbb R^d:1/2<\|y\|<1\}$ and $\Omega=A^n$. The Lean
statement proves

$$
0<V(\Omega),\qquad
\frac{V(\mathrm{good})}{V(\Omega)}\ge 1-\frac{1}{n^2}.
$$

Here $V(S)$ is the supremum of $|L|/M^{dn}$ over positive integers $M$
and finite lists $L$ of distinct grid indices whose half-open cubes of
side $1/M$ lie entirely in $S$. The statement expands this definition
in full. The proof includes finiteness of the volumes, positivity of the
denominator and the subdivision argument that turns counts into volume.

The following observations explain the usual probability interpretation.

* Uniform volume on $\Omega$ gives independent uniform points $y_i$ in $A$.
  Rotations preserve the annulus and its volume, so $u_i=y_i/\|y_i\|$
  are independent and uniform on the entire sphere.
* With an unnormalized vector $y_i$, the squared inequality
  $(\langle y_i,x\rangle-a_i)^2>r^2\|y_i\|^2$ expresses the same event.
  Divide the offset by $\|y_i\|>0$ to obtain the unit-normal convention.
* On bounded open sets, the grid definition gives ordinary volume.
  For example, the unions of all contained dyadic cubes increase to the
  set. Both sets here are open. Within $\Omega$, any covering can have
  its offsets clamped to $[-1,1]$, since every projection of the unit ball
  lies there. For each fixed point, coverage is a finite union of closed
  conditions. Intersect over the points, then project out the compact
  offset box. Coverability is therefore relatively closed in $\Omega$.

These observations explain the connection to normalized surface measure.
The Lean theorem works directly with $V$ on the product of annuli.
The identification with Mathlib's Lebesgue and spherical measures is
not a separate formalized result. The theorem concerns non-covering.
The asymptotic formula for the fraction of the ball left uncovered in
Theorem 3 lies outside this submission.

## Proof guide

1. **Count possible covers.** A cover yields a short record of selected
   planks and offsets. After revealing the record, many other directions
   have to pass individual tests. [Many](Plank/Many.lean) counts the
   records and [AllRows](Plank/AllRows.lean) applies the argument to a
   finite list of directions sampled with replacement.
2. **Control close pairs.** In the expansion of a sixteenth moment,
   at most 32 indices have appeared. A pair with a new endpoint is
   controlled by a row average. Pairs with both endpoints already present
   have at most $32^2$ choices. [Moments](Plank/Moments.lean) and
   [MomentBounds](Plank/MomentBounds.lean) bound the exceptional fraction.
   The record count and the pair estimate each cost at most $1/(2n^2)$
   at the geometric sample sizes.
3. **Handle all directions.** [Angles](Plank/Angles.lean) chooses a
   coordinate plane using a large two-by-two minor. In
   [AtlasInstance](Plank/AtlasInstance.lean) the test points come from
   one product of lattice clouds. To estimate a pair of planks, keep
   just the corresponding plane free. The other coordinates change
   only the offsets. [LatticeCap](Plank/LatticeCap.lean) counts nearby
   directions in the shell.
4. **Pass to real samples.** [AtlasSample](Plank/AtlasSample.lean) keeps
   a prefix of a longer sample and preserves the bound on the exceptional
   fraction. [SphereSample](Plank/SphereSample.lean) treats every point
   of each good cell and every real offset. [VolumeRatio](Plank/VolumeRatio.lean)
   passes from the finite counts to relative inner volume.

## Verification

The project pins Lean and Mathlib to `v4.35.0-rc2`. From the repository
root with Elan and Lake installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command fetches the Mathlib cache. [Audit.lean](Audit.lean)
prints the statement and axiom dependencies. The single `sorry` in
[Challenge.lean](Challenge.lean) is a placeholder for comparison.
The proof and its dependencies contain no placeholders.

Local checks used the pinned Lean compiler on all 91 project modules
with a fresh project build directory and cached Mathlib dependencies.
The target depends only on `propext`, `Classical.choice` and `Quot.sound`.
The exported target types matched up to bound variable names. NanoDa
and con-ron in verified mode accepted the solution export. These were
local checks on Windows. The registry's Linux sandbox has not been run.

For a sandboxed comparison in a supported environment, use
`lake comparator` with [comparator.json](comparator.json).

## Attribution

Haoran Luo directed the project, proposed proof ideas and simplifications,
and selected the statement. ChatGPT contributed to the mathematical
discovery, proof and exposition. Codex agents developed and checked the
Lean formalization. See [formalization.yaml](formalization.yaml) for the
full disclosure and sources. The repository uses the [MIT License](LICENSE).
