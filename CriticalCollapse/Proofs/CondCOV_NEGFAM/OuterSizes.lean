module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.CommonChart
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.SecondStripWidth
public import CriticalCollapse.Proofs.BnChainB.ExteriorBoundsOnRetainedCone

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA BnChainB DoubleNull Elem FrontierBP GammaCe Geom LocRi191 NCData Rrx294

/-- Uniform positive-order radial sizes on the second strip and the exterior
of every prescribed full member on the given background. -/
theorem COV_NEGFAM_outer_sizes {n : ℕ} (hn : 4 ≤ n) {Λ η : ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hη₁ : η ≤ 1/(4*(n:ℝ))) (κ CE CI : ℝ) :
    ∃ U > (0:ℝ), ∃ Vstar > (0:ℝ),
    ∀ a ∈ Ico (-U) 0, ∀ u ∈ Ioo a 0, ∀ V₀ ∈ Ioc 0 Vstar,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ, IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    ∃ M > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε ∈ Ioo 0 δ, ε < eps1 u →
    let c := b0c n
    let t := uEps ε
    let b := b0vC n Λ t
    let V := epsilonVSeam n c Λ ε
    let L := Icc (b0VGamma n t) V₀
    u < t → t < b → b < 0 → b0VGamma n t < V → V < 0 →
    ∀ W ∈ Ioo 0 V₀, ∀ {K J : ℝ → ℝ},
    IsIncrDiffeoOn 4 K (invFunOn K L) L (Icc t (K V₀)) →
    EqOn K (inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) →
    (∀ y, HasDerivAt K (J y) y ∧ 0 < J y) →
    ∀ {Ωd rd φd : ℝ × ℝ → ℝ} (dev : BackwardDevelopment 3 Λ (kM u t (K V₀))
      (dataM u t (K V₀)) centerLine (phiCenterLog (cEps c ε)) Ωd rd φd),
    dev.domain = kM u t (K V₀) →
    (∀ y ∈ L, dev.radius (t,K y) = rb (t,y) ∧ dev.scalar (t,K y) = (1-ε)*φb (t,y)) →
    let d := coneDatum u u (K W) dev.radius dev.scalar
    let ρ := fun y => dev.radius (u,K y)
    ρ 0 - ρ V ≤ M*ε ∧
    ∀ I ∈ [Icc (ρ V) (ρ 0), Icc (ρ 0) (ρ W)],
      ∀ j ∈ Icc (1:ℕ) 3, ∀ z ∈ I, |iteratedDerivWithin j d I z| ≤ M := by
  obtain ⟨UC,hUC,A,hA,hCurve⟩ := COV_NEGFAM_curve_data n hn Λ hΛ
  obtain ⟨US,hUS,eS,heS,hStrip⟩ := bn05d_second_strip_on_prescribed_cone hn hΛ hη hη₁ A hA
  let C₀ := max 1 CE
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨UE,hUE,hExterior⟩ := bn05d_exterior_on_prescribed_cone (C_I := CI) n hn hΛ hη hη₁ hC₀
  obtain ⟨UB,hUB,hB⟩ := NegativeCut.admissible_cone n hn Λ hΛ
  obtain ⟨UW,hUW,eW,heW,MW,_,width⟩ := COV_NEGFAM_second_strip_width hn hΛ hη hη₁ hA
  let U := min UB (min UC (min US (min UE UW)))
  let k := kappaLN n (b0c n) Λ
  let C₁ := max (max (max (max C₀ (C₀*(k/2))) 1) (4/k)) 1
  have hC₁ : 0 < C₁ := zero_lt_one.trans_le (le_max_right _ _)
  let Vstar := min 1 (128*C₁^2)⁻¹
  refine ⟨U,lt_min hUB.1 (lt_min hUC (lt_min hUS (lt_min hUE hUW))),Vstar,lt_min zero_lt_one (by positivity),?_⟩
  intro a ha u hu V₀ hV Ωb rb φb hBg
  have huAt {s : ℝ} (h : U ≤ s) : u ∈ Ico (-s) 0 :=
    ⟨(neg_le_neg h).trans (ha.1.trans hu.1.le),hu.2⟩
  have hStanding := (hB ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩ hu hV.1 hBg).2
  have hEnlarged := NegativeCut.enlarge_exterior (le_max_right 1 CE) hStanding
  have hUC' := huAt ((min_le_right _ _).trans (min_le_left _ _))
  have hUS' := huAt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUE' := huAt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left UE UW))))
  have hUW' := huAt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right UE UW))))
  have hCurve' := hCurve u hUC' V₀ hV.1 Ωb rb φb hStanding.1
  obtain ⟨M₁,hM₁,h₁⟩ := hStrip u hUS' V₀ ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ Ωb rb φb
    ⟨hStanding.1.1,hStanding.1.2.2⟩ hStanding.2.2.1 hCurve'
  obtain ⟨eE,heE,M₂,hM₂,h₂⟩ := hExterior u V₀ Ωb rb φb hu.2
    (by rw [abs_of_neg hu.2]; exact neg_le.mp hUE'.1) hV.1 hV.2 hEnlarged
  refine ⟨max (max M₁ M₂) MW,hM₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)),min eS (min eE eW),lt_min heS (lt_min heE heW),?_⟩
  intro ε he heps c t b V L hut htb hb hLV hVneg W hW K J hK hInner hJ Ωd rd φd dev hFull hTop d ρ
  let H := bnc01CommonCoordinate n t
  let D := kM u t (H W)
  obtain ⟨Ω,r,φ,hSol,hPos,hAxis,hSlope,hTrace,hZero,hR,hEq⟩ :=
    COV_NEGFAM_common_chart hn hΛ hu.1.le hut htb hb hW hBg hK hInner hJ dev hFull hTop
  have ht := htb.trans hb
  have hsₜ (v : ℝ) (hv : v ∈ Icc t (H W)) := hSlope (t,v) ⟨hut.le,le_rfl,hv⟩
  have hsᵤ (v : ℝ) (hv : v ∈ Icc u (H W)) := hSlope (u,v) ⟨le_rfl,hut.le,hv⟩
  have hStrip' := (h₁ ε he.1 (he.2.le.trans (min_le_left _ _)) heps t ht le_rfl W
    ⟨hW.1,hW.2.le⟩ Ω r φ hSol hPos hAxis hsₜ hsᵤ hTrace).2
  have hExt' := (h₂ ε ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ t ht le_rfl W ⟨hW.1,hW.2.le⟩
    Ω r φ hSol hPos hAxis hsₜ hsᵤ hTrace).2
  have hW' : W ∈ Icc (b0VGamma n t) W := ⟨(hLV.trans (hVneg.trans hW.1)).le,le_rfl⟩
  have hV' : V ∈ Icc (b0VGamma n t) W := ⟨hLV.le,(hVneg.trans hW.1).le⟩
  have h0' : (0:ℝ) ∈ Icc (b0VGamma n t) W := ⟨(hLV.trans hVneg).le,hW.1.le⟩
  change ∀ j ∈ _, ∀ z ∈ Icc (r (u,H V)) (r (u,H 0)), |iteratedDerivWithin j
    (coneDatum u u (H W) r φ) (Icc (r (u,u)) (r (u,H W))) z| ≤ M₁ at hStrip'
  change ∀ j ∈ _, ∀ z ∈ Icc (r (u,H 0)) (r (u,H W)), |iteratedDerivWithin j
    (coneDatum u u (H W) r φ) (Icc (r (u,u)) (r (u,H W))) z| ≤ M₂ at hExt'
  rw [hR V hV',hR 0 h0',hZero,hR W hW'] at hStrip'
  rw [hR 0 h0',hZero,hR W hW'] at hExt'
  obtain ⟨ht0,h0W,hNative,hNZero,hNSlope⟩ := NegativeCut.retained_cut_on_domain hn hΛ hu.1.le
    hut ht hW hBg hK hJ dev hFull (fun y hy => (hTop y hy).1)
  obtain ⟨hDiff,hReg⟩ := COV_NEGFAM_radial_datum hut (ht0.trans h0W) hNative hNZero
    (fun y hy => hNSlope (u,y) ⟨le_rfl,hut.le,hy⟩)
  have hRaise : Icc (b0VGamma n t) W ⊆ L := Icc_subset_Icc_right hW.2.le
  have hInside (y : ℝ) (hy : y ∈ Icc (b0VGamma n t) W) : K y ∈ Icc u (K W) :=
    ⟨hut.le.trans (hK.mapsTo (hRaise hy)).1,hK.strictMonoOn.monotoneOn (hRaise hy) (hRaise hW') hy.2⟩
  have hVS : ρ V < ρ 0 := hDiff.strictMonoOn (hInside V hV') (hInside 0 h0')
    (hK.strictMonoOn (hRaise hV') (hRaise h0') hVneg)
  have hEW : ρ 0 < ρ W := hDiff.strictMonoOn (hInside 0 h0') (hInside W hW') h0W
  have hzV : 0 ≤ ρ V := (hDiff.mapsTo (hInside V hV')).1
  have hH : 0 < ρ W := hzV.trans_lt (hVS.trans hEW)
  have hLift {l x : ℝ} (hl : 0 ≤ l) (hx : x ≤ ρ W) (hlx : l < x)
      {j : ℕ} (hj : j ≤ 3) {z : ℝ} (hz : z ∈ Icc l x) :
      iteratedDerivWithin j d (Icc l x) z =
        iteratedDerivWithin j (coneDatum u u (H W) r φ) (Icc 0 (ρ W)) z := by
    have hSub := Icc_subset_Icc hl hx
    calc
      _ = iteratedDerivWithin j d (Icc 0 (ρ W)) z := by
        simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
        rw [iteratedFDerivWithin_subset hSub (uniqueDiffOn_Icc hlx) (uniqueDiffOn_Icc hH)
          (hReg.of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ 3)) hz]
      _ = _ := iteratedDerivWithin_congr hEq (hSub hz)
  have hWidth := width u hUW' V₀ ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ Ωb rb φb
    hStanding.1 hStanding.2.2.1 hCurve' ε
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_right eE eW))⟩ heps hut htb hb hLV hVneg
    W ⟨hW.1,hW.2.le⟩ Ω r φ hSol hPos hAxis hsₜ hTrace
  change |r (u,H 0)-r (u,H V)| ≤ MW*ε at hWidth
  rw [hR 0 h0',hR V hV'] at hWidth
  refine ⟨(le_abs_self _).trans (hWidth.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.1.le)),?_⟩
  intro I hI j hj z hz
  rcases List.mem_cons.mp hI with eq | hI
  · subst I
    rw [hLift hzV hEW.le hVS hj.2 hz]
    exact (hStrip' j hj z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
  · obtain rfl := List.mem_singleton.mp hI
    rw [hLift (hzV.trans hVS.le) le_rfl hEW hj.2 hz]
    exact (hExt' j hj z hz).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- A uniform fixed-cone bound implies both weighted BN-05d outer bounds. -/
theorem COV_NEGFAM_outer_weights {x M z : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hM : 0 ≤ M) (hz : |z| ≤ M) (j : ℕ) (W : ℝ) :
    |z| ≤ M * (x^(-(j:ℝ)) + |W|^(1/2:ℝ) * x^(-20:ℝ)) ∧
    |z| ≤ M * x^(-(j:ℝ)) := by
  have hw := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx₁
    (neg_nonpos.mpr (Nat.cast_nonneg j : 0 ≤ (j:ℝ)))
  have h := hz.trans (le_mul_of_one_le_right hM hw)
  exact ⟨h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM),h⟩

end CriticalCollapse.Cond
