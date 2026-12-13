module

public import CriticalCollapse.Proofs.MiscBGB.SourceGammaWeight
public import CriticalCollapse.Proofs.MiscBGB.BackgroundCurve
public import CriticalCollapse.Proofs.MiscBGB.BackgroundSlopes
public import CriticalCollapse.Proofs.MiscBGB.ChartDomain

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Gt36

/-- S2-K20 source geometry (arXiv v1 L.1301): the actual Region II image
is dense in its interior, including its matching and initial edges. -/
theorem bgSource_outgoing_domain_dense {n : ℕ} (hn : 4 ≤ n)
    (Λ uIn : ℝ) :
    B0.toUV n '' B0.regionII n Λ uIn ⊆
      closure (interior (B0.toUV n '' B0.regionII n Λ uIn)) := by
  have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
  have he : 1 + alphaC (b0c n) / b0c n ^ 2 = b0c n ^ 2 + 2 := by
    rw [alphaC, mul_div_cancel_left₀ _ hc.ne']
    ring
  have hR : B0.regionII n Λ uIn = regionII (b0c n) Λ uIn := by
    simp only [B0.regionII, regionII, b0vC, b0K, b0z, zC, he, neg_mul]
  have hD : B0.toUV n '' B0.regionII n Λ uIn = regionIIV n (b0c n) Λ uIn := by
    rw [hR]
    rfl
  rw [hD]
  let g := fun u => coordV n (vCurve (b0c n) Λ u)
  have hg : Continuous g := by
    unfold g coordV vCurve
    fun_prop (disch := (first | positivity | (unfold alphaC; positivity)))
  have hRV : regionIIV n (b0c n) Λ uIn =
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ g p.1 ≤ p.2 ∧ p.2 < 0} := by
    ext p
    exact SmallB151.regionIIV_iff (by omega) (b0c n) Λ uIn p
  rw [hRV]
  exact above_graph_in_closure_interior hg uIn

/-- S2-K20 actual background adapter (BDFAM-CLOSE section 2.6):
the selected complete physical source supplies all Region II k-family
slopes with exponent 12, and the stronger radial-null exponent 8.
The entire source is instantiated internally. The width is a restriction
on evaluation points, and the coefficient precedes the cone and point.
Region I and the closed-cone extension remain separate obligations. -/
theorem bgSource_regionII_slopes {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) (B : ℝ) (hB : 1 ≤ B) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.regionII n Λ uIn
      let O := bgSourceOutgoingLapse hn hΛ uIn
      let r := bgSourceOutgoingRadius hn hΛ uIn
      let phi := bgSourceOutgoingScalar hn hΛ uIn
      ∀ p ∈ D, |p.2| ≤ B * |p.1| ^ ((b0c n ^ 2 + 2) / (2 * (n : ℝ))) →
        (∀ q : KFamily, |partialV D (q.value D O r phi) p| ≤ C * |p.1| ^ (-12 : ℝ)) ∧
        |partialV D (KFamily.value .radialNull D O r phi) p| ≤ C * |p.1| ^ (-8 : ℝ) := by
  let C0 := bgSourceCoefficient hn hΛ
  have hC0 : 0 < C0 := bgSourceCoefficient_pos hn hΛ
  let A := 1 + C0 + C0 ^ 2
  have hA : 1 ≤ A := by dsimp [A]; linarith [sq_nonneg C0]
  have hCA : C0 ≤ A := by dsimp [A]; nlinarith [sq_nonneg C0]
  have hC2A : C0 ^ 2 ≤ A := by dsimp [A]; linarith
  have hAp : 0 < A := by linarith
  have hInv : A⁻¹ ≤ C0⁻¹ := (inv_le_inv₀ hAp hC0).2 hCA
  let U := min (bgSourceCutoff hn hΛ) 1
  have hU : 0 < U := lt_min (bgSourceCutoff_pos hn hΛ) (by norm_num)
  have hU1 : U ≤ 1 := min_le_right _ _
  have hUS : U ≤ bgSourceCutoff hn hΛ := min_le_left _ _
  let J := {uIn : ℝ // uIn ∈ Ico (-U) 0}
  let D : J → Set (ℝ × ℝ) := fun j => B0.toUV n '' B0.regionII n Λ j.val
  let S : J → Set (ℝ × ℝ) := fun j => {p | p ∈ D j ∧
    |p.2| ≤ B * |p.1| ^ ((b0c n ^ 2 + 2) / (2 * (n : ℝ)))}
  let O : J → ℝ × ℝ → ℝ := fun j => bgSourceOutgoingLapse hn hΛ j.val
  let r : J → ℝ × ℝ → ℝ := fun j => bgSourceOutgoingRadius hn hΛ j.val
  let phi : J → ℝ × ℝ → ℝ := fun j => bgSourceOutgoingScalar hn hΛ j.val
  have hJ : ∀ j : J, j.val ∈ Ico (-bgSourceCutoff hn hΛ) 0 := by
    intro j
    exact ⟨by linarith [j.property.1],j.property.2⟩
  have hsol : ∀ j : J, IsDoubleNullSolution 3 Λ (D j) (O j) (r j) (phi j) :=
    fun j => (bgSource_spec hn hΛ j.val (hJ j)).2.1.2.1 3 (by norm_num)
  have hRows := fun j : J => (bgSource_spec hn hΛ j.val (hJ j)).2.1.2.2.2.2.2.1
  have hcn := b0Par_c_sq n hn
  obtain ⟨L,hL,hCurve⟩ := background_matching_curve hn hcn hΛ
  obtain ⟨C,hC,H⟩ := background_slope_core (J := J) hn
    (D := D) (S := S) (O := O) (r := r) (phi := phi)
    (uC := fun _ V => uCurve (b0c n) Λ (-|V| ^ (2*n)))
    (c := b0c n) hA hB hL hsol
    (fun j => bgSource_outgoing_domain_dense hn Λ j.val)
    (fun _ _ hp => hp.1)
    (by
      intro j p hp
      obtain ⟨q,hq,hqp⟩ := hp.1
      have hfst := congrArg (fun z : ℝ × ℝ => z.1) hqp
      change q.1 = p.1 at hfst
      refine ⟨abs_pos.mpr (by rw [← hfst]; exact hq.2.1.ne),?_⟩
      rw [← hfst,abs_of_neg hq.2.1]
      linarith [hq.1,j.property.1])
    (by intro j p hp; simpa only [hcn] using hp.2)
    (by intro j p hp; simpa only [hcn] using hCurve p.2)
    (by
      intro j p hp
      have hh := hRows j p hp.1
      exact ⟨(mul_le_mul_of_nonneg_right hInv (abs_nonneg _)).trans hh.1,
        hh.2.1.trans (mul_le_mul_of_nonneg_right hCA (abs_nonneg _))⟩)
    (by
      intro j p hp
      have hh := (hRows j p hp.1).2.2.2.2.2.2.2.2.2.1
      simpa only [Real.rpow_two] using
        hh.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (by
      intro j p hp
      have hh := hRows j p hp.1
      have hu0 : p.1 < 0 := by
        obtain ⟨q,hq,rfl⟩ := hp.1
        exact hq.2.1
      have hUp : 0 < |p.1| := abs_pos.mpr hu0.ne
      let W := |p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)
      have hW : 0 < W := by dsimp [W]; positivity
      have hv : 0 < partialV (D j) (r j) p :=
        (mul_pos (inv_pos.mpr hC0) hW).trans_le hh.2.2.1
      have ho : 0 < O j p := (hsol j).2.2.2.2.2.1 p hp.1
      have hgamma : bondiGamma (D j) (O j) (r j) p ≤
          C0 ^ 2 * |p.1| ^ (b0c n ^ 2) / W := by
        change O j p / partialV (D j) (r j) p ≤ _
        apply (div_le_div_iff₀ hv hW).2
        have hWL : W ≤ C0 * partialV (D j) (r j) p := by
          calc
            W = C0 * (C0⁻¹ * W) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hh.2.2.1 hC0.le
        calc
          O j p * W ≤ (C0 * |p.1| ^ (b0c n ^ 2)) *
            (C0 * partialV (D j) (r j) p) :=
              mul_le_mul hh.2.2.2.2.2.1 hWL hW.le (by positivity)
          _ = _ := by ring
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [hcn] using (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hh.2.2.1
      · simpa only [hcn] using hh.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCA (by positivity))
      · rw [background_gamma_weight hUp (by positivity)]
        have hb : bondiGamma (D j) (O j) (r j) p ≤ A * |p.1| ^ (b0c n ^ 2) / W :=
          hgamma.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC2A (Real.rpow_nonneg (abs_nonneg _) _)) hW.le)
        simpa only [W,hcn,mul_div_assoc] using hb
      · simpa only [hcn] using hh.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (by
      intro j p hp
      have hh := (hRows j p hp.1).2.2.2.2.2.2.1
      simp only [b0alpha,hcn] at hh
      simpa only [neg_div] using hh.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (by
      intro j p hp
      have hh := (hRows j p hp.1).2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [hcn] at hh
      simpa only [neg_div, add_comm] using hh.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (by
      intro j p hp
      have hh := (hRows j p hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [hcn] at hh
      simpa only [neg_div] using hh.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (by
      intro j p hp
      have hh := (hRows j p hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [hcn] at hh
      simpa only [neg_div] using hh.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (by
      intro j p hp
      have hh := (hRows j p hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [hcn] at hh
      simpa only [neg_div] using hh.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (by
      intro j p hp
      have hh := (hRows j p hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [hcn] at hh
      simpa only [neg_div] using hh.trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
  refine ⟨U,hU,hU1,hUS,C,hC,?_⟩
  intro uIn huIn D0 O0 r0 phi0 p hp hw
  exact H ⟨uIn,huIn⟩ p ⟨hp,hw⟩

end CriticalCollapse.MiscBGB
