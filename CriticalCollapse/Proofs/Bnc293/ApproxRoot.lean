module

public import CriticalCollapse.Proofs.Bnc293.ApproxNear
public import CriticalCollapse.Proofs.Bnc293.ConeSlope

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology YClass

/-- The cutoff log-lapse from: integrate the actual
Raychaudhuri source of the cutoff radius and scalar from the value zero. -/
noncomputable def coneCutoffLogLapse (H : ℝ) (χ : ℝ → ℝ) (ρ : ℝ)
    (r φ rS φS : ℝ → ℝ) : ℝ → ℝ :=
  conePrimitive (coneRaySource H (coneCutoffApprox χ ρ r rS) (coneCutoffApprox χ ρ φ φS))

/-- Graph node BNC09-Rp-LOC#approx-cone-data, analytic assembly
: the three defined cutoff data converge in their
C³/C⁴/C³ norms, equal the reference on [0,rho_n], and eventually have
the required norm and radius-slope bounds. hBn06 states all four BN-06
conclusions directly. The explicit width condition can be enforced when
choosing eta2; the separate reference-slope lemma proves why it suffices. -/
theorem bnc09RpLoc_approxConeData_of_inputs
    {H KC Λ ε q u : ℝ} (hH : 0 < H) (hKC : 0 ≤ KC)
    (hwidth : H ≤ 1/(8*(KC+1)))
    {χ φC rC ωC φS rS ωS : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hχnear : ∀ x ∈ Icc (0 : ℝ) 1, χ x = 1)
    (hχfar : ∀ x ≥ (2 : ℝ), χ x = 0)
    (hφC : ContDiffOn ℝ 3 φC (Icc 0 H)) (hrC : ContDiffOn ℝ 4 rC (Icc 0 H))
    (hωC : ContDiffOn ℝ 3 ωC (Icc 0 H))
    (hφS : ContDiffOn ℝ 3 φS (Icc 0 H)) (hrS : ContDiffOn ℝ 4 rS (Icc 0 H))
    (hωS : ContDiffOn ℝ 3 ωS (Icc 0 H))
    (hωC0 : ωC 0 = 0) (hωS0 : ωS 0 = 0)
    (hrC0 : derivWithin rC (Icc 0 H) 0 = 1/2)
    (hK : ckNorm 3 H φC+ckNorm 3 H ωC+ckNorm 4 H rC ≤ KC)
    (hBn06 :
      (∀ j ≤ 5, iteratedDerivWithin j φC (Icc 0 H) 0 = iteratedDerivWithin j φS (Icc 0 H) 0) ∧
      (∀ j ≤ 4, iteratedDerivWithin j rC (Icc 0 H) 0 = iteratedDerivWithin j rS (Icc 0 H) 0) ∧
      (∀ j ≤ 3, iteratedDerivWithin j ωC (Icc 0 H) 0 = iteratedDerivWithin j ωS (Icc 0 H) 0) ∧
      (iteratedDerivWithin 5 rC (Icc 0 H) 0-iteratedDerivWithin 5 rS (Icc 0 H) 0 =
        (3*|Λ|/16)*ε*(2-ε)*q^2/u^2 ∧
        iteratedDerivWithin 5 rC (Icc 0 H) 0 ≠ iteratedDerivWithin 5 rS (Icc 0 H) 0))
    (hRayC : ∀ x ∈ Icc 0 H,
      derivWithin ωC (Icc 0 H) x*derivWithin rC (Icc 0 H) x =
      derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) x+
        rC x*(derivWithin φC (Icc 0 H) x*derivWithin φC (Icc 0 H) x))
    (hRayS : ∀ x ∈ Icc 0 H,
      derivWithin ωS (Icc 0 H) x*derivWithin rS (Icc 0 H) x =
      derivWithin (derivWithin rS (Icc 0 H)) (Icc 0 H) x+
        rS x*(derivWithin φS (Icc 0 H) x*derivWithin φS (Icc 0 H) x))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρH : ∀ n, ρ n < H/4)
    (_hρmono : Antitone ρ) (hρlim : Tendsto ρ atTop (𝓝 0)) :
    let φn := fun n => coneCutoffApprox χ (ρ n) φC φS
    let rn := fun n => coneCutoffApprox χ (ρ n) rC rS
    let ωn := fun n => coneCutoffLogLapse H χ (ρ n) rC φC rS φS
    (∀ n, ContDiffOn ℝ 3 (φn n) (Icc 0 H) ∧ ContDiffOn ℝ 4 (rn n) (Icc 0 H) ∧ ωn n 0 = 0) ∧
    Tendsto (fun n => ckNorm 3 H (φn n-φC)+ckNorm 4 H (rn n-rC)+ckNorm 3 H (ωn n-ωC))
      atTop (𝓝 0) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ContDiffOn ℝ 3 (ωn n) (Icc 0 H) ∧
      (∀ y ∈ Icc 0 (ρ n), φn n y=φS y ∧ rn n y=rS y ∧ ωn n y=ωS y) ∧
      ckNorm 3 H (φn n)+ckNorm 3 H (ωn n)+ckNorm 4 H (rn n) ≤ KC+1 ∧
      (∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin (rn n) (Icc 0 H) y) ∧
      (∀ y ∈ Icc 0 H, derivWithin (ωn n) (Icc 0 H) y*derivWithin (rn n) (Icc 0 H) y =
        derivWithin (derivWithin (rn n) (Icc 0 H)) (Icc 0 H) y+
          rn n y*(derivWithin (φn n) (Icc 0 H) y*derivWithin (φn n) (Icc 0 H) y)) := by
  intro φn rn ωn
  have hp (n : ℕ) : ContDiffOn ℝ 3 (φn n) (Icc 0 H) :=
    bnc09RpLoc_cutoff_contDiffOn (hχ.of_le (by norm_num)) hφC hφS
  have hr (n : ℕ) : ContDiffOn ℝ 4 (rn n) (Icc 0 H) :=
    bnc09RpLoc_cutoff_contDiffOn hχ hrC hrS
  have hpe : Tendsto (fun n => ckNorm 3 H (φn n-φC)) atTop (𝓝 0) :=
    bnc09RpLoc_cutoff_data_tendsto (k := 3) hH (hχ.of_le (by norm_num)) hχfar hφC hφS
      (fun j hj => hBn06.1 j (hj.trans (by decide))) hρ hρlim
  have hre : Tendsto (fun n => ckNorm 4 H (rn n-rC)) atTop (𝓝 0) :=
    bnc09RpLoc_cutoff_data_tendsto hH hχ hχfar hrC hrS hBn06.2.1 hρ hρlim
  have hrK : ckNorm 4 H rC ≤ KC := by
    linarith [ckNorm_nonneg (k := 3) (ℓ := H) (f := φC),ckNorm_nonneg (k := 3) (ℓ := H) (f := ωC)]
  have hslope := bnc09RpLoc_reference_slope hH hKC hwidth hrC hrK hrC0
  obtain ⟨hwzero,hwgood,hwe⟩ := bnc09RpLoc_lapse_tendsto hH hr hp hrC hφC hωC hωC0 hslope hRayC hre hpe
  have hsum : Tendsto (fun n => ckNorm 3 H (φn n-φC)+ckNorm 4 H (rn n-rC)+ckNorm 3 H (ωn n-ωC))
      atTop (𝓝 0) := by
    simpa only [ωn,rn,φn,coneCutoffLogLapse,add_zero] using (hpe.add hre).add hwe
  refine ⟨fun n => ⟨hp n,hr n,hwzero n⟩,hsum,?_⟩
  have hsmall : ∀ᶠ n in atTop,
      ckNorm 3 H (φn n-φC)+ckNorm 4 H (rn n-rC)+ckNorm 3 H (ωn n-ωC) < 1 :=
    hsum.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  have hgood : ∀ᶠ n in atTop,
      ContDiffOn ℝ 3 (ωn n) (Icc 0 H) ∧
      (∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin (rn n) (Icc 0 H) y) ∧
      (∀ y ∈ Icc 0 H, derivWithin (ωn n) (Icc 0 H) y*derivWithin (rn n) (Icc 0 H) y =
        derivWithin (derivWithin (rn n) (Icc 0 H)) (Icc 0 H) y+
          rn n y*(derivWithin (φn n) (Icc 0 H) y*derivWithin (φn n) (Icc 0 H) y)) := hwgood
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (hgood.and hsmall)
  refine ⟨n₀,?_⟩
  intro n hn
  obtain ⟨⟨hwn,hlow,hRayn⟩,hnorm⟩ := hn₀ n hn
  have hρH' : ρ n ≤ H := by have := hρH n; linarith
  have her : EqOn (rn n) rS (Icc 0 (ρ n)) := fun y hy => bnc09RpLoc_cutoff_near (hρ n) hχnear hy
  have hep : EqOn (φn n) φS (Icc 0 (ρ n)) := fun y hy => bnc09RpLoc_cutoff_near (hρ n) hχnear hy
  have hew := bnc09RpLoc_lapse_near hH (hρ n) hρH' (hr n) (hp n) hrS hφS hωS hωS0 hlow her hep hRayS
  have triangle {m : ℕ} {f g : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Icc 0 H))
      (hg : ContDiffOn ℝ m g (Icc 0 H)) : ckNorm m H f ≤ ckNorm m H (f-g)+ckNorm m H g := by
    have he := bnc09RpLoc_ckNorm_add hH (hf.sub hg) hg
    change ckNorm m H (f-g+g) ≤ ckNorm m H (f-g)+ckNorm m H g at he
    simpa only [sub_add_cancel] using he
  refine ⟨hwn,fun y hy => ⟨hep hy,her hy,hew hy⟩,?_,hlow,hRayn⟩
  have htφ := triangle (hp n) hφC
  have htr := triangle (hr n) hrC
  have htω := triangle hwn hωC
  linarith

end CriticalCollapse.Bnc293
