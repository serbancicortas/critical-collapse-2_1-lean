module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RetainedMember

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA DoubleNull Elem FrontierBP Geom LocRi191

set_option autoImplicit false

/-- Geometry on the cropped polygon and the full native traces used by BN-THM. -/
def RetainedCone (n : ℕ) (Λ u V₀ S ε : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ)
    (K : ℝ → ℝ) (Ω r φ : ℝ × ℝ → ℝ) : Prop :=
    let q := b0c n ^ 2
    let t := uEps ε
    let L := Icc (b0VGamma n t) V₀
    let cut := invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀)
    let X := K (cut S)
    let datum := phiCenterLog ((1-ε)*b0c n)
    (u < t ∧ t < K 0 ∧ K 0 < X ∧
      IsDoubleNullSolution 3 Λ (kM u t X) Ω r φ ∧ r (u,u) = 0 ∧
      ∀ v ∈ Icc u X, 0 < partialV (kM u t X) r (u,v)) ∧
    u < t ∧ t < 0 ∧ cut S ∈ Ioo 0 V₀ ∧
      IsIncrDiffeoOn 4 K (invFunOn K L) L (Icc t (K V₀)) ∧
      EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) ∧
      ∃ (J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
        (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
        ∃ dev : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀))
          centerLine datum (fun p => Real.exp (Gcc258.mixedDatum t datum XL p).2.1)
          (fun p => (Gcc258.mixedDatum t datum XL p).1)
          (fun p => (Gcc258.mixedDatum t datum XL p).2.2),
        IsMaximalBackwardDevelopment dev ∧ dev.domain = kM u t (K V₀) ∧
        dev.lapse = Ω ∧ dev.radius = r ∧ dev.scalar = φ ∧
        (∀ V ∈ L, r (t,K V) = rb (t,V) ∧ φ (t,K V) = (1-ε)*φb (t,V)) ∧
        ∀ V ∈ Icc 0 V₀, Ω (t,K V)*J V / bnTildeJacobian n u V₀ Ωb rb ε V =
          |t|^(-ε*q*(2-ε))*Ωb (t,V)

/-- Choose a single family on the original retained interval, carrying the
quantifiers of COV-NEGFAM and the native member data used by BN-THM. -/
theorem COV_NEGFAM_physical_family (h₆ : Skel.COV_V6) (Λ : ℝ) (hΛ : Λ < 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let q := b0c n^2
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(q+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ Cd > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    ∀ ε ∈ Ioo (0:ℝ) δ,
    let t := uEps ε
    let L := Icc (b0VGamma n t) V₀
    let T := bnTildeV n u V₀ Ωb rb ε
    let cut := invFunOn T (Icc 0 V₀)
    let X := K ε (cut S)
    let datum := phiCenterLog ((1-ε)*b0c n)
    (u < t ∧ t < K ε 0 ∧ K ε 0 < X ∧
      IsDoubleNullSolution 3 Λ (kM u t X) (Ω ε) (r ε) (φ ε) ∧ r ε (u,u) = 0 ∧
      ∀ v ∈ Icc u X, 0 < partialV (kM u t X) (r ε) (u,v)) ∧
    |r ε (u,K ε 0) - rb (u,0)| ≤ Cd*ε*|u|^(q+2-2*η) ∧
    (∀ w ∈ Icc 0 (min (min 1 (κ/(2*(max 1 (max A CE)))) * (4:ℝ)^(-(q+2)) * V₀/2) V₀),
      |r ε (u,K ε (cut w)) - rb (u,w)| ≤ Cd*ε*|u|^(q+2-2*η)) ∧
    (A ≤ CE → ∀ w ∈ Icc 0 S,
      |r ε (u,K ε (cut w)) - rb (u,w)| ≤ Cd*ε*|u|^(q+2-2*η)) ∧
    (u < t ∧ t < 0 ∧ cut S ∈ Ioo 0 V₀ ∧
      IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) L) L (Icc t (K ε V₀)) ∧
      EqOn (K ε) (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) ∧
      ∃ (J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
        (∀ V, HasDerivAt (K ε) (J V) V ∧ 0 < J V) ∧
        ∃ dev : BackwardDevelopment 3 Λ (kM u t (K ε V₀)) (dataM u t (K ε V₀))
          centerLine datum (fun p => Real.exp (Gcc258.mixedDatum t datum XL p).2.1)
          (fun p => (Gcc258.mixedDatum t datum XL p).1)
          (fun p => (Gcc258.mixedDatum t datum XL p).2.2),
        IsMaximalBackwardDevelopment dev ∧ dev.domain = kM u t (K ε V₀) ∧
        dev.lapse = Ω ε ∧ dev.radius = r ε ∧ dev.scalar = φ ε ∧
        (∀ V ∈ L, r ε (t,K ε V) = rb (t,V) ∧ φ ε (t,K ε V) = (1-ε)*φb (t,V)) ∧
        ∀ V ∈ Icc 0 V₀, Ω ε (t,K ε V)*J V / bnTildeJacobian n u V₀ Ωb rb ε V =
          |t|^(-ε*q*(2-ε))*Ωb (t,V)) := by
  classical
  let η := min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hη : η ∈ Ioc (0:ℝ) η := ⟨lt_min (by positivity)
    (div_pos (b0Par_two_sub_alpha n hn).2.1 (by norm_num)),le_rfl⟩
  obtain ⟨A,hA,h⟩ := COV_NEGFAM_retained_member h₆ n hn Λ hΛ η hη
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,Cd,hCd,hCones⟩ := h κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb hBg q S u hu
  obtain ⟨δ,hδ,hEach⟩ := hCones a ha V₀ hV Ωb rb φb hBg u hu
  choose K J XL dev hMembers using hEach
  let Kf := fun ε => if he : ε ∈ Ioo 0 δ then K ε he else id
  let Ωf := fun ε => if he : ε ∈ Ioo 0 δ then (dev ε he).lapse else Ωb
  let rf := fun ε => if he : ε ∈ Ioo 0 δ then (dev ε he).radius else rb
  let φf := fun ε => if he : ε ∈ Ioo 0 δ then (dev ε he).scalar else φb
  refine ⟨Cd,hCd,δ,hδ,Kf,Ωf,rf,φf,?_⟩
  intro ε hε
  rw [show Kf ε = K ε hε by apply dite_eq_left hε,
    show Ωf ε = (dev ε hε).lapse by apply dite_eq_left hε,
    show rf ε = (dev ε hε).radius by apply dite_eq_left hε,
    show φf ε = (dev ε hε).scalar by apply dite_eq_left hε]
  obtain ⟨hMax,hFull,hK,hJ,hChart,hTr,hScale,hCut,_,hut,hStart,hEnd,hSol,hZero,hSlope,
    hSeam,hSmall,hLarge⟩ := hMembers ε hε
  exact ⟨⟨hut,hStart,hEnd,hSol,hZero,hSlope⟩,hSeam,hSmall,hLarge,
    hut,uEps_neg hε.1,hCut,hK,hChart,J ε hε,XL ε hε,hJ,dev ε hε,hMax,hFull,
    rfl,rfl,rfl,(fun V hv => ⟨(hTr V hv).1,(hTr V hv).2.1⟩),hScale⟩

end CriticalCollapse.Cond
