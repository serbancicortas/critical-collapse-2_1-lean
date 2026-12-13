module

public import CriticalCollapse.Proofs.Rrx294.EnergyClosure

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.8): finitely many
positive-power remainders have one positive cutoff after their
coefficients have been fixed. The bound holds on the entire closed
scale interval, including zero. -/
theorem strip2B_uniformRemainders {ι : Type*} [Fintype ι]
    (K θ : ι → ℝ) (hθ : ∀ i, 0 < θ i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U > 0, U ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) U, ∀ i, K i*x^(θ i) ≤ δ := by
  classical
  have hsingle : ∀ i, ∃ U > 0, ∀ x ∈ Icc (0 : ℝ) U, K i*x^(θ i) ≤ δ := by
    intro i
    let q := δ/(|K i|+1)
    have hq : 0 < q := div_pos hδ (by positivity)
    refine ⟨q^(1/θ i),Real.rpow_pos_of_pos hq _,?_⟩
    intro x hx
    have hp : (q^(1/θ i))^(θ i) = q := by
      rw [← Real.rpow_mul hq.le,one_div_mul_cancel (hθ i).ne',Real.rpow_one]
    have hxpow : x^(θ i) ≤ q := by
      simpa only [hp] using Real.rpow_le_rpow hx.1 hx.2 (hθ i).le
    calc
      K i*x^(θ i) ≤ (|K i|+1)*x^(θ i) :=
        mul_le_mul_of_nonneg_right (by linarith only [le_abs_self (K i)])
          (Real.rpow_nonneg hx.1 _)
      _ ≤ (|K i|+1)*q := mul_le_mul_of_nonneg_left hxpow (by positivity)
      _ = δ := by dsimp [q]; field_simp
  have hfinite : ∀ s : Finset ι, ∃ U > 0, U ≤ 1 ∧
      ∀ x ∈ Icc (0 : ℝ) U, ∀ i ∈ s, K i*x^(θ i) ≤ δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,le_rfl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨U,hU,hU1,HU⟩ := ih
      obtain ⟨V,hV,HV⟩ := hsingle i
      refine ⟨min U V,lt_min hU hV,(min_le_left _ _).trans hU1,?_⟩
      intro x hx j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact HV x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
      · exact HU x ⟨hx.1,hx.2.trans (min_le_left _ _)⟩ j hj
  obtain ⟨U,hU,hU1,HU⟩ := hfinite Finset.univ
  exact ⟨U,hU,hU1,fun x hx i => HU x hx i (Finset.mem_univ i)⟩

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.8): choose the common
bootstrap constant from the four leading coefficients first, and then
one cone cutoff for all four M-dependent remainders and the logarithmic
Z0 smallness. The dependence K(M) is arbitrary, so no circular smallness
choice is hidden. No solution estimate is asserted by this helper. -/
theorem strip2B_nonCircularConstants (C1 C2 C3 C4 : ℝ)
    (K θ : Fin 4 → ℝ → ℝ) (hθ : ∀ i M, 0 < θ i M)
    {z : ℝ} (hz : 0 < z) :
    ∃ M > 0, ∃ U > 0, U ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) U,
      M*x^z ≤ 1/2 ∧
      C1+K 0 M*x^(θ 0 M) ≤ M/2 ∧
      C2+K 1 M*x^(θ 1 M) ≤ M/2 ∧
      C3+K 2 M*x^(θ 2 M) ≤ M/2 ∧
      C4+K 3 M*x^(θ 3 M) ≤ M/2 := by
  obtain ⟨M,hM,HM⟩ := Rrx294.strip2_commonBootstrapConstant C1 C2 C3 C4
  let Ks : Option (Fin 4) → ℝ := fun i => i.elim M (fun j => K j M)
  let ts : Option (Fin 4) → ℝ := fun i => i.elim z (fun j => θ j M)
  have hts : ∀ i, 0 < ts i := by
    rintro (_ | i)
    · exact hz
    · exact hθ i M
  have hδ : 0 < min (M/4) (1/2) := lt_min (by positivity) (by norm_num)
  obtain ⟨U,hU,hU1,HU⟩ := strip2B_uniformRemainders Ks ts hts hδ
  refine ⟨M,hM,U,hU,hU1,?_⟩
  intro x hx
  have hsmall : M*x^z ≤ 1/2 :=
    (HU x hx none).trans (min_le_right _ _)
  have hrem : ∀ i, K i M*x^(θ i M) ≤ M/4 :=
    fun i => (HU x hx (some i)).trans (min_le_left _ _)
  exact ⟨hsmall,HM _ _ _ _ (hrem 0) (hrem 1) (hrem 2) (hrem 3)⟩

end CriticalCollapse.RrChainC
