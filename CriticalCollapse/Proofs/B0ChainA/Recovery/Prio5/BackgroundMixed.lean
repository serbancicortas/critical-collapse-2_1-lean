module

public import CriticalCollapse.Proofs.B0ChainA.JetGeometry
public import CriticalCollapse.Proofs.B0ChainA.JetTransport
public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio5
open Set Filter Topology B0 B0.Hyp51 B0ChainA

/-- Graph node B0-HYP51, carrier conversion (BRANCH-ZERO L221–251,
L287–294): the source V-words of UVf equal the u-slice derivatives of
normal jets on the actual curved REG41 domain. All top slice derivatives
are derived from the local equations, including at the initial endpoint.
This is a source-data helper, with no additional regularity assumption. -/
theorem physicalBackground_mixed {n : ℕ} (hn : 1 ≤ n) {Λ a : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) {r l φ : ℝ × ℝ → ℝ}
    (h : ConeInputs n Λ a r l φ) :
    let D := toUV n '' regionII n Λ a ∪ coneC0minus a
    let I := Ico a 0
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ u ∈ I,
      (Cm232.mixedV I D m φ (u,0) =
        (partialV D)^[m-1] (partialU D (partialV D φ)) (u,0) ∧
        HasDerivWithinAt (fun s => (partialV D)^[m] φ (s,0))
          (Cm232.mixedV I D m φ (u,0)) I u) ∧
      (Cm232.mixedV I D m l (u,0) =
        (partialV D)^[m-1] (partialU D (partialV D l)) (u,0) ∧
        HasDerivWithinAt (fun s => (partialV D)^[m] l (s,0))
          (Cm232.mixedV I D m l (u,0)) I u)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ I,
      Cm232.mixedV I D m r (u,0) =
        (partialV D)^[m-1] (partialU D (partialV D r)) (u,0) ∧
      HasDerivWithinAt (fun s => (partialV D)^[m] r (s,0))
        (Cm232.mixedV I D m r (u,0)) I u) ∧
    (∀ u ∈ I, Cm232.mixedV I D 0 r (u,0) = partialU D r (u,0)) := by
  dsimp only
  let D := toUV n '' regionII n Λ a ∪ coneC0minus a
  let I := Ico a 0
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Ico a 0
  have hlocal (u : ℝ) (hu : u ∈ I) := jet_background_local hn hΛ ha h u hu
  have transfer {u : ℝ} (hu : u ∈ I) {Q : Rectangle}
      (hp : (u,0) ∈ Q.domain) (he : D =ᶠ[𝓝 (u,0)] Q.domain)
      (hQI : Q.I =ᶠ[𝓝 u] I) (f H : ℝ × ℝ → ℝ) (m : ℕ)
      (hEq : EqOn (partialU Q.domain (partialV Q.domain f)) H Q.domain)
      (hd : HasDerivWithinAt (fun s => v Q m f (s,0))
        (v Q (m-1) H (u,0)) Q.I u) :
      Cm232.mixedV I D m f (u,0) =
        (partialV D)^[m-1] (partialU D (partialV D f)) (u,0) ∧
      HasDerivWithinAt (fun s => (partialV D)^[m] f (s,0))
        (Cm232.mixedV I D m f (u,0)) I u := by
    have hUV := partial_domain_eventually he
      (pure_domain_eventually he 1 (EventuallyEq.rfl (f := f))) true
    simp only [Function.iterate_one,reg41Partial_true] at hUV
    have hT := (pure_domain_eventually he (m-1) hUV).self_of_nhds
    have hR : (partialV D)^[m-1] (partialU D (partialV D f)) (u,0) =
        v Q (m-1) H (u,0) :=
      hT.trans (Calc.iterate_partialV_congr (m-1) hEq hp)
    have hdI := jet_transfer_slice m he hQI hd
    have hM : Cm232.mixedV I D m f (u,0) = v Q (m-1) H (u,0) :=
      hdI.derivWithin (hI u hu)
    exact ⟨hM.trans hR.symm,hM.symm ▸ hdI⟩
  refine ⟨?_,?_,?_⟩
  · intro m hm1 hm3 u hu
    obtain ⟨Q,hp,hQ,he,hQI⟩ := hlocal u hu
    obtain ⟨hφ,hl⟩ := (b0Jet_transport_onRectangle hQ).1 m hm1 hm3 (u,0) hp
    exact ⟨transfer hu hp he hQI φ (G Q r φ) m hQ.scalar_eq hφ,
      transfer hu hp he hQI l (HL Q Λ l φ) m hQ.lapse_eq hl⟩
  · intro m hm1 hm4 u hu
    obtain ⟨Q,hp,hQ,he,hQI⟩ := hlocal u hu
    exact transfer hu hp he hQI r (HR Λ l r) m hQ.radius_eq
      ((b0Jet_transport_onRectangle hQ).2.1 m hm1 hm4 (u,0) hp)
  · intro u hu
    obtain ⟨Q,hp,hQ,he,hQI⟩ := hlocal u hu
    have hd := Calc.hasDerivWithinAt_slice_partialU hp.2
      ((hQ.r_regular.differentiableOn (by norm_num)) (u,0) hp)
    have hdI := hd.congr_set hQI
    have hU := (partial_domain_eventually he (EventuallyEq.rfl (f := r)) true).self_of_nhds
    change partialU D r (u,0) = partialU Q.domain r (u,0) at hU
    change derivWithin (fun s => r (s,0)) I u = _
    exact (hdI.derivWithin (hI u hu)).trans hU.symm

end CriticalCollapse.B0ChainARecovery.Prio5
