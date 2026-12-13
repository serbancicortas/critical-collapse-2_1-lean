module

public import CriticalCollapse.Proofs.MiscBGB.SourceGammaWeight
public import CriticalCollapse.Proofs.MiscBGB.BackgroundSlopes

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Gt36

/-- IIF-BG S1 normalization (II-F-CLOSE section 2.1): the source
radius error and radius-u error give the stated absolute constants after
the uniform cutoff C*U <= 1/6. -/
theorem background_source_radius_rows {U q C r ru : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hCU : C * U ≤ 1 / 6)
    (hR : |r - U / 2| ≤ C * U ^ (q + 2))
    (hRU : |ru + 1 / 2| ≤ C * U ^ 2) :
    U / 3 ≤ r ∧ r ≤ U ∧ |ru| ≤ 1 := by
  have hp : U ^ (q + 2) ≤ U ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [hq])
  have hR' := hR.trans (mul_le_mul_of_nonneg_left hp hC)
  rw [Real.rpow_two] at hR'
  have hm := mul_le_mul_of_nonneg_right hCU hU.le
  have he : |r - U / 2| ≤ U / 6 := by nlinarith only [hR',hm]
  have hsq : U ^ 2 ≤ U := by nlinarith only [hU,hU1]
  have hru := hRU.trans ((mul_le_mul_of_nonneg_left hsq hC).trans hCU)
  refine ⟨?_,?_,?_⟩
  · linarith only [(abs_le.mp he).1]
  · linarith only [(abs_le.mp he).2,hU]
  · have hh := abs_add_le (ru + 1 / 2) (-(1 / 2) : ℝ)
    have heq : ru + 1 / 2 + (-(1 / 2) : ℝ) = ru := by ring
    rw [heq] at hh
    norm_num at hh
    linarith only [hh,hru]

/-- IIF-BG actual Region II bounds (II-F-CLOSE section 2.1 S1-S6):
the selected physical background satisfies the exact first six source rows
throughout its Region II chart. A single coefficient and source cutoff
precede every cone and point. This is the Region II adapter; it makes no
claim to supply the Region I half or the C-epsilon trace S7. -/
theorem bgSource_regionII_firstStripBounds {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.regionII n Λ uIn
      let O := bgSourceOutgoingLapse hn hΛ uIn
      let r := bgSourceOutgoingRadius hn hΛ uIn
      let phi := bgSourceOutgoingScalar hn hΛ uIn
      let g := bondiGamma D O r
      ∀ p ∈ D,
        |p.1| / 3 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU D r p| ≤ 1 ∧
        O p = g p * partialV D r p ∧ O p ≤ C * |p.1| ^ (b0c n ^ 2) ∧
        partialV D r p ≤ C * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        g p ≤ C * |p.1| ^ (b0c n ^ 2) /
          (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        |partialU D phi p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        |partialV D phi p| ≤ C *
          (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-1 / 2 : ℝ) + |p.1| ^ (b0c n ^ 2 + 1)) := by
  let C0 := bgSourceCoefficient hn hΛ
  have hC0 : 0 < C0 := bgSourceCoefficient_pos hn hΛ
  let U := min (bgSourceCutoff hn hΛ) (min 1 (1 / (6 * C0)))
  have hU : 0 < U := lt_min (bgSourceCutoff_pos hn hΛ) (lt_min (by norm_num) (by positivity))
  have hU1 : U ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hUS : U ≤ bgSourceCutoff hn hΛ := min_le_left _ _
  have hUC : U ≤ 1 / (6 * C0) := (min_le_right _ _).trans (min_le_right _ _)
  let C := 1 + C0 + C0 ^ 2 + |b0c n|
  have hC : 0 < C := by dsimp [C]; positivity
  have h0C : C0 ≤ C := by dsimp [C]; nlinarith [sq_nonneg C0,abs_nonneg (b0c n)]
  have h2C : C0 ^ 2 ≤ C := by dsimp [C]; linarith only [hC0,abs_nonneg (b0c n)]
  have hcC : C0 + |b0c n| ≤ C := by dsimp [C]; nlinarith [sq_nonneg C0]
  have hq := (b0Par_c_sq_mem n hn).1
  refine ⟨U,hU,hU1,hUS,C,hC,?_⟩
  intro uIn huIn D O r phi g p hp
  have huSource : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huIn.1,hUS],huIn.2⟩
  have hpSource := hp
  change p ∈ B0.toUV n '' B0.regionII n Λ uIn at hpSource
  have hu0 : p.1 < 0 := by
    obtain ⟨q,hq,rfl⟩ := hpSource
    exact hq.2.1
  have hUp : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hUU : |p.1| ≤ U := by
    obtain ⟨q,hq,hqp⟩ := hpSource
    have hfst := congrArg (fun z : ℝ × ℝ => z.1) hqp
    change q.1 = p.1 at hfst
    rw [abs_of_neg hu0,← hfst]
    linarith only [hq.1,huIn.1]
  have hUle1 := hUU.trans hU1
  have hCU : C0 * |p.1| ≤ 1 / 6 := by
    have h := mul_le_mul_of_nonneg_left (hUU.trans hUC) hC0.le
    have he : C0 * (1 / (6 * C0)) = 1 / 6 := by field_simp
    rwa [he] at h
  obtain ⟨_,_,hvl,hvh,_,hoh,hpu,_,herr,hru,_,_,hpv,_⟩ :=
    (bgSource_spec hn hΛ uIn huSource).2.1.2.2.2.2.2.1 p hpSource
  have hRadius := background_source_radius_rows hUp hUle1
    (le_trans (by norm_num : (0 : ℝ) ≤ 7 / 8) hq.1) hC0.le hCU
    (r := r p) (ru := partialU D r p)
    (by simpa only [abs_of_neg hu0] using herr) hru
  have hS : 0 < |p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1) :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hUp _) (by positivity)
  have hv : 0 < partialV D r p := (mul_pos (inv_pos.mpr hC0) hS).trans_le hvl
  have hg : g p ≤ C0 ^ 2 * |p.1| ^ (b0c n ^ 2) /
      (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) := by
    change O p / partialV D r p ≤ _
    apply (div_le_div_iff₀ hv hS).2
    have hSL : |p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1) ≤
        C0 * partialV D r p := by
      calc
        _ = C0 * (C0⁻¹ * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hvl hC0.le
    calc
      _ ≤ (C0 * |p.1| ^ (b0c n ^ 2)) * (C0 * partialV D r p) :=
        mul_le_mul hoh hSL hS.le (by positivity)
      _ = _ := by ring
  have hphi : |partialU D phi p| ≤ (C0 + |b0c n|) * |p.1| ^ (-1 : ℝ) := by
    apply background_scalar_u hUp hUle1 (by linarith only [hq.1]) hq.2.le hC0.le
    exact hpu
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hRadius.1
  · exact hRadius.2.1
  · exact hRadius.2.2
  · exact (div_mul_cancel₀ _ hv.ne').symm
  · exact hoh.trans (mul_le_mul_of_nonneg_right h0C (by positivity))
  · exact hvh.trans (mul_le_mul_of_nonneg_right h0C (by positivity))
  · exact hg.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2C (by positivity)) hS.le)
  · exact hphi.trans (mul_le_mul_of_nonneg_right hcC (by positivity))
  · simpa only [neg_div] using hpv.trans (mul_le_mul_of_nonneg_right h0C (by positivity))

end CriticalCollapse.MiscBGB
