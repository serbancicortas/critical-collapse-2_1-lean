module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripStandingBondiScalar
public import CriticalCollapse.Proofs.BnChainA.PrescribedConeUniqueness
public import CriticalCollapse.Proofs.BnChainB.EqualRadius

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA BnChainB Elem Geom NCData Rrx294
 
set_option autoImplicit false

/-- Identification of the lower polygon and its prescribed traces inside a retained cone. -/
def RetainedFirstStrip (n : ℕ) (Λ u ε X : ℝ) (K : ℝ → ℝ) (Ω r φ rb φb : ℝ × ℝ → ℝ) : Prop :=
  let c := b0c n
  let t := uEps ε
  let z := vCurveEps c Λ ε u
  let s := epsilonSeam c Λ ε
  let P := kM u t s
  (if z ≤ t then z else K (b0Vchart n z)) = z ∧ K (epsilonVSeam n c Λ ε) = s ∧
  u < t ∧ t < s ∧ s < 0 ∧ u ≤ z ∧ z ≤ s ∧ s ≤ X ∧
  IsDoubleNullSolution 3 Λ P Ω r φ ∧ HasCenterData P (phiCenterLog (cEps c ε)) Ω r φ ∧
  (∀ v ∈ Icc t s, 0 < partialV P r (t,v)) ∧
  (∀ v ∈ Icc t s, r (t,v) = rb (t,b0Vchart n v) ∧ φ (t,v) = (1-ε)*φb (t,b0Vchart n v)) ∧
  StrictMonoOn (fun v => r (u,v)) (Icc u X)

/-- Transfer the uniform standing first-strip bound to the retained inverse
on any full cone having the prescribed lower solution and terminal traces. -/
theorem COV_NEGFAM_first_strip_size {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ u ∈ Ico (-U) (0:ℝ), ∃ M > 0, ∃ cap > 0,
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n u V₀) Ωb rb φb →
    HasCenterData (b0D u) (phiCenterLog (b0c n)) (paperLapse n Ωb)
      (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min cap (eps1 u)),
    let c := b0c n
    let t := uEps ε
    let z := vCurveEps c Λ ε u
    let s := epsilonSeam c Λ ε
    let P := kM u t s
    u < t → t < s → u ≤ z → z ≤ s →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (X : ℝ), s ≤ X →
    IsDoubleNullSolution 3 Λ P Ω r φ →
    HasCenterData P (phiCenterLog (cEps c ε)) Ω r φ →
    (∀ v ∈ Icc t s, 0 < partialV P r (t,v)) →
    (∀ v ∈ Icc t s, r (t,v) = rb (t,b0Vchart n v) ∧ φ (t,v) = (1-ε)*φb (t,b0Vchart n v)) →
    StrictMonoOn (fun v => r (u,v)) (Icc u X) →
    let J := Icc (r (u,z)) (r (u,s))
    ∀ j ≤ 3, ∀ ρ ∈ J, |iteratedDerivWithin j (coneDatum u u X r φ) J ρ| ≤ M := by
  let η := (6*(n:ℝ)-1)/(160*(n:ℝ)^2)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨U,hU,each⟩ := EpsChainB.firstStrip_standingBondiScalar hn hΛ 0 le_rfl ⟨hη,le_rfl⟩
  refine ⟨U,hU,?_⟩
  intro u hu
  obtain ⟨M,hM,cap,hcap,standing⟩ := each u hu
  refine ⟨M,hM,cap,hcap,?_⟩
  intro V₀ hV Ωb rb φb hBg hBgAxis ε he c t z s P hut hts huz hzs Ω r φ X hsX
    hSol hAxis hSlope hTrace hMono J
  obtain ⟨_,_,_,_,_,_,d,_,hFull,hTop,_,hdMono,_,hBound,_⟩ :=
    standing V₀ hV Ωb rb φb hBg hBgAxis ε he
  have hD : d.domain = P := Subset.antisymm d.sub hFull
  have ds := d.solution
  rw [hD] at ds
  obtain ⟨_,hr,hφ⟩ := bnasm_covered_cone_uniqueness hΛ hut hts hSol ds
    (fun p hp off => lt_of_le_of_ne (hAxis.1 p hp).1
      (Ne.symm fun hz => off ((hAxis.1 p hp).2.mp hz)))
    (fun p hp off => d.positive p (hFull hp) off)
    (fun p hp => ⟨(hAxis.1 p hp.1).2.mpr hp.2,(hAxis.2 p hp.1 hp.2).1,
      (hAxis.2 p hp.1 hp.2).2.2.2.2.1,(hAxis.2 p hp.1 hp.2).2.1⟩)
    (fun p hp => by simpa only [hD] using d.centre p ⟨hFull hp.1,hp.2⟩)
    hSlope (fun v hv => by
      have hd := hTop v ⟨hut.le,le_rfl,hv⟩
      exact ⟨hd.1.trans (hTrace v hv).1.symm,hd.2.trans (hTrace v hv).2.symm⟩)
  let I := Icc z s
  let R := fun v => d.radius (u,v)
  have line (v : ℝ) (hv : v ∈ I) : (u,v) ∈ P := ⟨le_rfl,hut.le,huz.trans hv.1,hv.2⟩
  have hCont : ContinuousOn R I := ds.2.2.2.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) line
  have hImage : R '' I = J := by
    change R '' I = Icc (r (u,z)) (r (u,s))
    rw [hr (line z ⟨le_rfl,hzs⟩),hr (line s ⟨hzs,le_rfl⟩)]
    exact hCont.image_Icc_of_monotoneOn hzs hdMono.monotoneOn
  let f := (fun v => d.scalar (u,v)) ∘ invFunOn R I
  have hEq : EqOn (coneDatum u u X r φ) f J := by
    intro ρ hρ
    obtain ⟨v,hv,rfl⟩ := hImage.symm ▸ hρ
    have hvX : v ∈ Icc u X := ⟨huz.trans hv.1,hv.2.trans hsX⟩
    change φ (u,invFunOn (fun y => r (u,y)) (Icc u X) (d.radius (u,v))) =
      d.scalar (u,invFunOn R I (R v))
    rw [hdMono.injOn.leftInvOn_invFunOn hv,← hr (line v hv),hMono.injOn.leftInvOn_invFunOn hvX]
    exact hφ (line v hv)
  change ∀ j ≤ 3, ∀ ρ ∈ R '' I, |iteratedDerivWithin j f (R '' I) ρ| ≤ M at hBound
  rw [hImage] at hBound
  intro j hj ρ hρ
  rw [iteratedDerivWithin_congr hEq hρ]
  exact hBound j hj ρ hρ

end CriticalCollapse.Cond
