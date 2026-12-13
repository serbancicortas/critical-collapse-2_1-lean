module

public import CriticalCollapse.Proofs.RrChainE.RegionILapseSources
public import CriticalCollapse.Proofs.RrChainA.FirstLapseCrude
public import CriticalCollapse.Proofs.RrChainE.AnomalyConsumers

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull GarfExact GammaCe Rij276 RrChainE

set_option autoImplicit false

/-- The signed first lapse row and the anomaly factor imply a uniform
physical lapse bound on each outgoing segment from the centre. -/
theorem rrF1RI_crudeLapseFromSignedJet {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ c M F : ℝ} (hs : IsDoubleNullSolution 3 Λ G Ω r φ) (hG : G ⊆ D0)
    (hM : 0 ≤ M) (hc : c^2 ≤ 1)
    {u v : ℝ} (huv : u ≤ v) (hv : v < 0) (hu : |u| ≤ 1)
    (hseg : ∀ x ∈ Icc u v, (u,x) ∈ G) (hCentre : Ω (u,u) = 1)
    (hLog : F*Real.log (|u|/|v|) ≤ 4*Real.log 2)
    (hSigned : ∀ x ∈ Icc u v,
      |partialV G (logLapseError Ω c) (u,x)| ≤
        M*(|u|^((1-c^2)*(3+2*c^2)/2)*Real.sqrt (|u|/|x|)) + M*F*|x|⁻¹) :
    Ω (u,v) ≤ Real.exp (M*(2+4*Real.log 2))*(|u|/|v|)^(c^2) := by
  let L := logLapseError Ω c
  have hΩ : ∀ p ∈ G, 0 < Ω p := hs.2.2.2.2.2.1
  have hGar : ∀ p ∈ D0, 0 < lapse c p := (garfExact_solution c 2 le_rfl).2.2.2.2.2.1
  have hGarf : ContDiffOn ℝ 1 (fun p => Real.log (lapse c p)) D0 :=
    (((garfExact_solution c 2 le_rfl).2.2.1.of_le (by norm_num))).log
      (fun p hp => (hGar p hp).ne')
  have hL : DifferentiableOn ℝ L G :=
    ((hs.2.2.1.differentiableOn (by norm_num)).log (fun p hp => (hΩ p hp).ne')).sub
      ((hGarf.differentiableOn (by norm_num)).mono hG)
  have hu0 : u < 0 := huv.trans_lt hv
  have hLcentre : L (u,u) = 0 := by
    unfold L logLapseError
    have h := GarfEight.garfEight_lapseSize c (p := (u,u)) ⟨le_rfl,hu0⟩
    have hgs : lapse c (u,u) ≤ 1 := by
      simpa only [GarfEight.scaleRatio, div_self (abs_pos.mpr hu0.ne).ne', Real.one_rpow] using h.2.2.1
    rw [hCentre, le_antisymm hgs h.2.2.2, sub_self]
  let k := fun x => L (u,x) + 2*M*Real.sqrt (-x) + M*F*Real.log (-x)
  have hk (x : ℝ) (hx : x ∈ Icc u v) :
      HasDerivWithinAt k (partialV G L (u,x) - M/(Real.sqrt (-x)) - M*F/(-x)) (Icc u v) x := by
    have hx0 : 0 < -x := neg_pos.mpr (hx.2.trans_lt hv)
    have hd₁ := (Real.hasDerivAt_sqrt hx0.ne').comp x (hasDerivAt_neg x)
    have hd₂ := (Real.hasDerivAt_log hx0.ne').comp x (hasDerivAt_neg x)
    convert ((trace_hasDerivWithinAt hseg (hL (u,x) (hseg x hx))).add
      (hd₁.const_mul (2*M)).hasDerivWithinAt).add (hd₂.const_mul (M*F)).hasDerivWithinAt using 1
    · funext y
      simp only [k, Pi.add_apply, Function.comp_apply]
    · field_simp [(Real.sqrt_pos.2 hx0).ne', hx0.ne']
      ring
  have hUpper (x : ℝ) (hx : x ∈ Icc u v) :
      partialV G L (u,x) ≤ M/(Real.sqrt (-x)) + M*F/(-x) := by
    have hx0 : x < 0 := hx.2.trans_lt hv
    have hδ : 0 ≤ (1-c^2)*(3+2*c^2)/2 := by
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hc) (by positivity)) (by norm_num)
    have hU : Real.sqrt |u| ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu
    have hRoot : Real.sqrt (|u|/|x|) ≤ (Real.sqrt |x|)⁻¹ := by
      rw [Real.sqrt_div (abs_nonneg _), div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) hU
    have hWeight : |u|^((1-c^2)*(3+2*c^2)/2)*Real.sqrt (|u|/|x|) ≤ (Real.sqrt |x|)⁻¹ :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.rpow_le_one (abs_nonneg _) hu hδ)).trans hRoot
    have h := (le_abs_self (partialV G L (u,x))).trans (hSigned x hx)
    have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_left hWeight hM) le_rfl)
    simpa only [div_eq_mul_inv, abs_of_neg hx0] using h'
  have hMono : AntitoneOn k (Icc u v) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u v)
    · exact fun x hx => (hk x hx).continuousWithinAt
    · intro x hx
      exact ((hk x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [((hk x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
      linarith only [hUpper x (interior_subset hx)]
  have hcomp := hMono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  dsimp only [k] at hcomp
  rw [hLcentre,zero_add] at hcomp
  have hLog' : F * (Real.log (-u)-Real.log (-v)) ≤ 4*Real.log 2 := by
    simpa only [abs_of_neg hu0, abs_of_neg hv,
      Real.log_div (neg_pos.mpr hu0).ne' (neg_pos.mpr hv).ne'] using hLog
  have hSqrtU : Real.sqrt (-u) ≤ 1 := by
    rw [← abs_of_neg hu0, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hu
  have hLbound : L (u,v) ≤ M*(2+4*Real.log 2) := by
    have hLogM := mul_le_mul_of_nonneg_left hLog' hM
    have hRootU := mul_le_mul_of_nonneg_left hSqrtU (show 0 ≤ 2*M by positivity)
    have hRootV : 0 ≤ 2*M*Real.sqrt (-v) := by positivity
    nlinarith only [hcomp,hLogM,hRootU,hRootV]
  have hp := hseg v ⟨huv,le_rfl⟩
  have hExp := Real.exp_le_exp.mpr hLbound
  change Real.exp (Real.log (Ω (u,v))-Real.log (lapse c (u,v))) ≤ _ at hExp
  rw [Real.exp_sub, Real.exp_log (hΩ _ hp), Real.exp_log (hGar _ (hG hp))] at hExp
  have hBound := (div_le_iff₀ (hGar _ (hG hp))).mp hExp
  exact hBound.trans (by
    simpa only [GarfEight.scaleRatio, mul_comm] using
      mul_le_mul_of_nonneg_left (GarfEight.garfEight_lapseSize c (hG hp)).2.2.1
        (Real.exp_pos (M*(2+4*Real.log 2))).le)

/-- I-1 and I-4, the physical lapse source errors in the perturbed power
weight. The anomaly factor and the power in the physical lapse are kept
separate so the original and perturbed parameters retain their roles. -/
theorem rrF1RI_physicalLapseErrors {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ c M F A : ℝ} (hs : IsDoubleNullSolution 3 Λ G Ω r φ) (hG : G ⊆ D0)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hF1 : F ≤ 1) (hc : c^2 ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ G) (hu : |p.1| ≤ 1) (h₁ h₂ : ℝ) :
    let q := (|p.1|/|p.2|)^(c^2)
    let logΩ := fun x => Real.log (Ω x)
    let ℓ₁ := partialV G logΩ p-h₁
    let ℓ₂ := partialV G (partialV G logΩ) p-h₂
    Ω p ≤ A*q →
    |partialV G (logLapseError Ω c) p-h₁| ≤
      M*(|p.1|^((1-c^2)*(3+2*c^2)/2)*Real.sqrt (|p.1|/|p.2|)) →
    |h₁| ≤ M*F*|p.2|⁻¹ → |h₂| ≤ M*F*|p.2|^(-2 : ℝ) →
    let C := A*(M+(3*M+M^2)*(M+1)^2)
    |partialV G Ω p-Ω p*ℓ₁| ≤ C*F*q*|p.2|⁻¹ ∧
    |partialV G (partialV G Ω) p-Ω p*(ℓ₂+ℓ₁^2)| ≤ C*F*q*|p.2|^(-2 : ℝ) := by
  intro q logΩ ℓ₁ ℓ₂ hΩ hL h1 h2 C
  have hp0 := hG hp
  have hv : 0 < |p.2| := abs_pos.mpr hp0.2.ne
  have hvu : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hp0.2, abs_of_neg (hp0.1.trans_lt hp0.2)]
    exact neg_le_neg hp0.1
  have hv1 := hvu.trans hu
  let Q := |p.2|⁻¹
  have hQ : 0 ≤ Q := by positivity
  have hPow : |p.2|^(-2 : ℝ) = Q^2 := by
    rw [Real.rpow_neg hv.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  have hδ : 0 ≤ (1-c^2)*(3+2*c^2)/2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hc) (by positivity)) (by norm_num)
  have hSqrt : Real.sqrt (|p.1|/|p.2|) ≤ Q := by
    have hsum : |p.1| * |p.2| ≤ 1 := by
      simpa using mul_le_mul hu hv1 hv.le zero_le_one
    have hSq : (Real.sqrt (|p.1|/|p.2|) * |p.2|)^2 = |p.1| * |p.2| := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      field_simp
    have hMul : Real.sqrt (|p.1|/|p.2|) * |p.2| ≤ 1 := by nlinarith only [hSq, hsum]
    simpa only [one_div] using (le_div_iff₀ hv).2 hMul
  have hB : |p.1|^((1-c^2)*(3+2*c^2)/2)*Real.sqrt (|p.1|/|p.2|) ≤ Q :=
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.rpow_le_one (abs_nonneg _) hu hδ)).trans hSqrt
  have hPos := hs.2.2.2.2.2.1 p hp
  have hg := garfExact_solution c 2 le_rfl
  have hGLog : ContDiffOn ℝ 1 (fun z => Real.log (lapse c z)) D0 :=
    (hg.2.2.1.of_le (by norm_num)).log (fun x hx => (hg.2.2.2.2.2.1 x hx).ne')
  have hcAbs : |c| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg c) zero_le_one, sq_abs, one_pow]
    exact hc
  have hRef : |partialV G (fun z => Real.log (lapse c z)) p| ≤ Q := by
    rw [Model2.partialV_subset hG hs.2.1 hp (hGLog.differentiableOn (by norm_num) p hp0)]
    simpa only [Real.rpow_neg_one] using (GarfEight.garfEight_sourceBounds c hcAbs hp0).2.2.2.2.2.2.1
  have hId := partialV_sub (hs.2.1 p hp)
    ((hs.2.2.1.differentiableOn (by norm_num) p hp).log hPos.ne')
    ((hGLog.mono hG).differentiableOn (by norm_num) p hp)
  change partialV G (logLapseError Ω c) p = _ at hId
  have hEll : ℓ₁ = partialV G (logLapseError Ω c) p-h₁ +
      partialV G (fun z => Real.log (lapse c z)) p := by
    dsimp only [ℓ₁,logΩ]
    linarith only [hId]
  have hEllBound : |ℓ₁| ≤ (M+1)*Q := by
    rw [hEll, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (hL.trans (mul_le_mul_of_nonneg_left hB hM)) hRef)
  let P := (M+1)*Q
  have hQP : Q ≤ P := le_mul_of_one_le_left hQ (by linarith only [hM])
  have h1' : |h₁| ≤ M*F*P := h1.trans (mul_le_mul_of_nonneg_left hQP (by positivity))
  have h2' : |h₂| ≤ M*F*P^2 := by
    rw [hPow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ hQP 2) (by positivity))
  have hCross := rrF1RI_lapseCrossTerms hM hF hF1 (hQ.trans hQP) h1' h2' hEllBound
    (show P*P ≤ P^2 by rw [sq]) (le_refl (a := P^2))
  obtain ⟨hSplit₁,hSplit₂⟩ := rrF1RI_lapseSourceSplit hs hp h₁ h₂
  change partialV G Ω p-Ω p*ℓ₁ = _ at hSplit₁
  change partialV G (partialV G Ω) p-Ω p*(ℓ₂+ℓ₁^2) = _ at hSplit₂
  have hq : 0 < q := Real.rpow_pos_of_pos (div_pos (abs_pos.mpr (hp0.1.trans_lt hp0.2).ne) hv) _
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (hPos.le.trans hΩ) hq
  have hCoef₁ : A*M ≤ C := by
    dsimp [C]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hA
  have hCoef₂ : A*((3*M+M^2)*(M+1)^2) ≤ C := by
    dsimp [C]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM) hA
  constructor
  · rw [hSplit₁, abs_mul, abs_of_pos hPos]
    calc
      _ ≤ (A*q)*(M*F*Q) := mul_le_mul hΩ h1 (abs_nonneg _) (hPos.le.trans hΩ)
      _ = (A*M)*F*q*Q := by ring
      _ ≤ C*F*q*Q := by gcongr
  · rw [hSplit₂, abs_mul, abs_of_pos hPos, hPow]
    calc
      _ ≤ (A*q)*((M+2*M+M^2)*F*P^2) := mul_le_mul hΩ hCross (abs_nonneg _) (hPos.le.trans hΩ)
      _ = (A*((3*M+M^2)*(M+1)^2))*F*q*Q^2 := by dsimp only [P]; ring
      _ ≤ C*F*q*Q^2 := by gcongr

end CriticalCollapse.Cond
