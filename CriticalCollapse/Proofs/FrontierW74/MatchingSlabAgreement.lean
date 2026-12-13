module

public import CriticalCollapse.Proofs.FrontierW74.CurveEndpointJets
public import CriticalCollapse.Proofs.FrontierW74.MatchingAmbientSlab

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set RrChainB

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2). Restricting the
prescribed and normalized fields to the same Region I interval identifies
all three readings on its corrected coordinate image, including the
matching endpoint. The ambient lapse uses the Jacobian of the composition. -/
theorem rr64b2Sides_matchingSlabAgreement {m u l h : ℝ} (hm : 0 < m) (hlh : l < h) (hh : h < 0)
    {F E : ℝ → ℝ} {D G : Set (ℝ × ℝ)}
    {Ω r φ ΩI rI φI Ωhat rhat φhat : ℝ × ℝ → ℝ}
    (hΩ : EqOn ΩI Ω G) (hr : EqOn rI r G) (hφ : EqOn φI φ G) :
    let Q := fun v : ℝ => -|v|^(1/(2*m))
    let J := Icc (Q l) (Q h)
    let K := Icc (F (Q l)) (F (Q h))
    let w := Function.invFunOn F J
    let chart := fun p : ℝ × ℝ => (p.1,F (Q p.2))
    let L := fun x => Real.log ((2*m*|x|^(2*m-1)*ΩI (u,outgoingPowerInverse m x))*Real.exp (-E x))
    let R := fun x => rI (u,outgoingPowerInverse m x)
    let P := fun x => φI (u,outgoingPowerInverse m x)
    ContinuousOn F J → StrictMonoOn F J →
    (∀ v ∈ Icc l h, (u,v) ∈ G ∧ chart (u,v) ∈ D ∧
      Ωhat (chart (u,v)) = (2*m*|Q v|^(2*m-1)*Ω (u,v))*Real.exp (-E (Q v)) ∧
      rhat (chart (u,v)) = r (u,v) ∧ φhat (chart (u,v)) = φ (u,v)) →
    MapsTo (fun t => (u,t)) K D ∧
    EqOn (L ∘ w) (fun t => Real.log (Ωhat (u,t))) K ∧
    EqOn (R ∘ w) (fun t => rhat (u,t)) K ∧
    EqOn (P ∘ w) (fun t => φhat (u,t)) K := by
  intro Q J K w chart L R P hFC hFM hData
  have hq : 0 < 1/(2*m) := by positivity
  have hQC : Continuous Q := (continuous_abs.rpow_const (fun _ => Or.inr hq.le)).neg
  have hQM : StrictMonoOn Q (Icc l h) := by
    intro v hv z hz hvz
    have hv₀ : v < 0 := hv.2.trans_lt hh
    have hz₀ : z < 0 := hz.2.trans_lt hh
    dsimp only [Q]
    rw [abs_of_neg hv₀,abs_of_neg hz₀]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hz₀.le) (neg_lt_neg hvz) hq)
  have hQim : Q '' Icc l h = J := hQC.continuousOn.image_Icc_of_monotoneOn hlh.le hQM.monotoneOn
  have hJne : Q l < Q h := hQM ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh
  have hFim : F '' J = K := hFC.image_Icc_of_monotoneOn hJne.le hFM.monotoneOn
  have hPoint (t : ℝ) (ht : t ∈ K) :
      (u,t) ∈ D ∧ (L ∘ w) t = Real.log (Ωhat (u,t)) ∧
        (R ∘ w) t = rhat (u,t) ∧ (P ∘ w) t = φhat (u,t) := by
    obtain ⟨s,hs,rfl⟩ := hFim ▸ ht
    obtain ⟨v,hv,rfl⟩ := hQim ▸ hs
    obtain ⟨hvG,hvD,hvΩ,hvr,hvφ⟩ := hData v hv
    have hv₀ := hv.2.trans_lt hh
    have hInv : w (F (Q v)) = Q v := hFM.injOn.leftInvOn_invFunOn hs
    have hBack : outgoingPowerInverse m (Q v) = v := rrF1ChDef_powerInverse_left hm hv₀
    refine ⟨hvD,?_,?_,?_⟩
    · change L (w (F (Q v))) = Real.log (Ωhat (chart (u,v)))
      rw [hInv,hvΩ]
      dsimp only [L]
      rw [hBack,hΩ hvG]
    · change R (w (F (Q v))) = rhat (chart (u,v))
      rw [hInv,hvr]
      dsimp only [R]
      rw [hBack,hr hvG]
    · change P (w (F (Q v))) = φhat (chart (u,v))
      rw [hInv,hvφ]
      dsimp only [P]
      rw [hBack,hφ hvG]
  exact ⟨fun t ht => (hPoint t ht).1,fun t ht => (hPoint t ht).2.1,
    fun t ht => (hPoint t ht).2.2.1,fun t ht => (hPoint t ht).2.2.2⟩

end CriticalCollapse.FrontierW74
