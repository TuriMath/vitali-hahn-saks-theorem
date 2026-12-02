# Vitali–Hahn–Saks theorem

Let `(S, 𝓑)` be a measurable space and `(λₙ)` a sequence of finite complex measures such that `λ(B) = lim λₙ(B)` exists in `ℂ` for every measurable `B`. Then `λ` is countably additive, hence a finite complex measure, and `sup ‖λₙ‖_TV < ∞` and `‖λ‖_TV < ∞`. Moreover, if `m` is a finite measure with `|λₙ| ≪ m` for all `n`, then `|λ| ≪ m`, and the `λₙ` are uniformly absolutely continuous with respect to `m`: for every `ε > 0` there is `δ > 0` with `m(B) < δ ⇒ |λₙ(B)| < ε` for all `n`. The Lean statement covers these first two bullets of the source (countable additivity and boundedness; absolute continuity).

**Source:** Wikipedia, "Vitali–Hahn–Saks theorem"; Dunford and Schwartz, *Linear Operators I*, III.7.
**Status:** verified, Tier 3.

## What is checked

`Theorems/VitaliHahnSaks/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

A Baire-category argument on the indicators of measurable sets, which form a closed subset of `L¹(m)` and so a complete space. Uniform absolute continuity comes from a ball inside one of the closed sets `F_k`. Uniform boundedness comes from decomposing `S` into finitely many pieces that are either small or `δ`-indivisible, so no atom theory is needed. Countable additivity of the limit follows from uniformly small tails. Mathlib lacked finiteness of the variation of a complex measure; it is derived from `VectorMeasure.bound` and a `4K` bound.

Main Mathlib lemmas: `MeasureTheory.Lp`, `MeasureTheory.indicatorConstLp`, `nonempty_interior_of_iUnion_of_closed`, `IsClosed.completeSpace_coe`, `TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.measure_limsup_atTop_eq_zero`, `MeasureTheory.VectorMeasure.le_variation`, `MeasureTheory.VectorMeasure.exists_lt_sum_of_lt_variation`, `ENNReal.tendsto_tsum_compl_atTop_zero`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
