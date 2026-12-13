module

public import CriticalCollapse.Proofs.BnChainB.BackgroundJets
public import CriticalCollapse.Proofs.BnChainB.PositiveOrderCharts
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function Elem

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, first-strip sides).
The logarithmic chart integrand on the nonconstant side is the scaled
logarithm of twice the prescribed background slope. Compactness bounds
all its source derivatives through order three simultaneously, and
the physical outgoing chart transfers those bounds to the closed strip. -/
theorem bncdCH_first_strip_source_log_jets
    {D S : Set (ℝ × ℝ)} {E : Set ℝ} {r : ℝ × ℝ → ℝ}
    {l b vEnd : ℝ → ℝ} {x : ℝ → ℝ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hD : UniqueDiffOn ℝ D)
    (hS : IsCompact S) (hSub : S ⊆ D)
    (hr : ContDiffOn ℝ 4 r D) (hPos : ∀ p ∈ D, 0 < partialV D r p)
    (hE : E ⊆ Icc (0:ℝ) 1)
    (hwidth : ∀ ε ∈ E, l ε < b ε ∧ uEps ε < vEnd ε)
    (hTrace : ∀ ε ∈ E, ∀ v ∈ Icc (uEps ε) (vEnd ε), (uEps ε,v) ∈ S)
    (hx : ∀ ε ∈ E, ContDiffOn ℝ 3 (x ε) (Icc (l ε) (b ε)))
    (hMap : ∀ ε ∈ E, MapsTo (x ε) (Icc (l ε) (b ε)) (Icc (uEps ε) (vEnd ε)))
    (hxB : ∀ ε ∈ E, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z ∈ Icc (l ε) (b ε),
      |iteratedDerivWithin j (x ε) (Icc (l ε) (b ε)) z| ≤ K) :
    let H := fun ε V => ε*(2-ε)*Real.log (2*partialV D r (uEps ε,x ε V))
    ∃ B > 0, ∀ ε ∈ E,
      ContDiffOn ℝ 3 (H ε) (Icc (l ε) (b ε)) ∧
      ∀ j : ℕ, j ≤ 3 → ∀ V ∈ Icc (l ε) (b ε),
        |iteratedDerivWithin j (H ε) (Icc (l ε) (b ε)) V| ≤ B := by
  intro H
  let L := fun p => Real.log (2*partialV D r p)
  have hL : ContDiffOn ℝ 3 L D :=
    (contDiffOn_const.mul (Calc.contDiffOn_partialV (n := 3) hD hr)).log
      (fun p hp => (mul_pos (by norm_num) (hPos p hp)).ne')
  obtain ⟨M,hM,hMB⟩ := bncdTU_compact_field_jets (F := fun _ => L) hD hS hSub
    (fun _ => hL)
  let B := 5*M*K^3
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro ε hε
  let I := Icc (l ε) (b ε)
  let J := Icc (uEps ε) (vEnd ε)
  let A := fun v => L (uEps ε,v)
  let q := ε*(2-ε)
  have hI := uniqueDiffOn_Icc (hwidth ε hε).1
  have hJ := uniqueDiffOn_Icc (hwidth ε hε).2
  have hLine : ∀ v ∈ J, (uEps ε,v) ∈ D := fun v hv => hSub (hTrace ε hε v hv)
  have hA : ContDiffOn ℝ 3 A J := hL.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have hComp : ContDiffOn ℝ 3 (A ∘ x ε) I := hA.comp (hx ε hε) (hMap ε hε)
  have hq : |q| ≤ 1 := by
    have hε' := hE hε
    rw [abs_of_nonneg (mul_nonneg hε'.1 (by linarith [hε'.2]))]
    nlinarith [sq_nonneg (ε-1)]
  refine ⟨contDiffOn_const.mul hComp,?_⟩
  intro j hj V hV
  have hSource (i : ℕ) (hi : i ≤ 3) :
      |iteratedDerivWithin i A J (x ε V)| ≤ M := by
    rw [bncdTU_slice_jet hD hJ (uEps ε) hLine i
      (hL.of_le (by exact_mod_cast hi)) (x ε V) (hMap ε hε hV)]
    exact hMB 0 i hi _ (hTrace ε hε _ (hMap ε hε hV))
  have hBound : |iteratedDerivWithin j (A ∘ x ε) I V| ≤ B := by
    rcases Nat.eq_zero_or_pos j with rfl | hjPos
    · have hMBound : M ≤ B := by
        have hk := one_le_pow₀ hK (n := 3)
        have hMK := mul_le_mul_of_nonneg_left hk hM.le
        dsimp [B]
        nlinarith
      rw [iteratedDerivWithin_zero]
      change |A (x ε V)| ≤ B
      exact (by simpa only [iteratedDerivWithin_zero] using hSource 0 (by omega : 0 ≤ 3) :
        |A (x ε V)| ≤ M).trans hMBound
    · exact bncdCH_positive_order_composition hK hM.le hI hJ
        (hx ε hε) hA (hMap ε hε) hV (fun i h1 h3 => hxB ε hε i h1 h3 V hV)
        (fun i _ hi => hSource i hi) j hjPos hj
  change |iteratedDerivWithin j (fun V => q*(A ∘ x ε) V) I V| ≤ B
  rw [iteratedDerivWithin_const_mul_field q (A ∘ x ε),abs_mul]
  exact (mul_le_mul hq hBound (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

end CriticalCollapse.BnChainB
