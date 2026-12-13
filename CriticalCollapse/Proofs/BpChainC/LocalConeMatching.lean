module

public import CriticalCollapse.Proofs.BpChainC.BackgroundReduction
public import CriticalCollapse.Proofs.BpChainC.GeneralCones
public import CriticalCollapse.Proofs.BpChainC.BarCollar
public import CriticalCollapse.Proofs.BpChainC.BootstrapSet
public import CriticalCollapse.Proofs.BpChainB.ExactRepresentations
public import CriticalCollapse.Proofs.BpChainB.LocalEstimates

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292

/-- BP-PERT-LOC,: agreement on the incoming
cone determines the frozen incoming derivatives on that cone. -/
theorem incoming_trace_partialU {D E : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {a b : ℝ} (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g E)
    (hlineD : ∀ u ∈ Ico a b, (u,0) ∈ D)
    (hlineE : ∀ u ∈ Ico a b, (u,0) ∈ E)
    (heq : ∀ u ∈ Ico a b, f (u,0) = g (u,0)) {u : ℝ} (hu : u ∈ Ico a b) :
    partialU D f (u,0) = partialU E g (u,0) := by
  have hd := BpTsc.traceU_derivative (hf _ (hlineD u hu)) hlineD
  have he := BpTsc.traceU_derivative (hg _ (hlineE u hu)) hlineE
  have hdv := hd.derivWithin (uniqueDiffOn_Ico a b u hu)
  have hev := he.derivWithin (uniqueDiffOn_Ico a b u hu)
  exact hdv.symm.trans ((derivWithin_congr heq (heq u hu)).trans hev)

/-- BP-PERT-LOC,: the entire incoming
matching data and positive outgoing derivative follow from reduction and
the common background gauge, without independent matching assumptions. -/
theorem bpPertLoc_incoming_matching {p : ℕ} {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (lam : ℝ) (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D O r phi) :
    ∀ u ∈ Ico (-vStar) 0,
      (u,0) ∈ barD r0 vStar D ∧
      barPull r0 vStar r (u,0) = -u/2 ∧
      barPull r0 vStar r0 (u,0) = -u/2 ∧
      barG r0 vStar D O r (u,0) = barG r0 vStar D₀ Ω0 r0 (u,0) ∧
      partialU (barD r0 vStar D) (barPull r0 vStar r) (u,0) =
        partialU (barD r0 vStar D₀) (barPull r0 vStar r0) (u,0) ∧
      Real.sqrt (barPull r0 vStar r (u,0))*partialU (barD r0 vStar D) (barPull r0 vStar phi) (u,0) =
        Real.sqrt (barPull r0 vStar r0 (u,0))*partialU (barD r0 vStar D₀) (barPull r0 vStar φ0Dev) (u,0) ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) (u,0) =
        partialV (barD r0 vStar D₀) (barPull r0 vStar r0) (u,0) ∧
      0 < partialV (barD r0 vStar D) (barPull r0 vStar r) (u,0) := by
  have red := bpRed_background hΛ hvStar ⟨hD₀Dom,hm0⟩ hBlowup lam hm
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have h00 : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := h00.symm ▸ hm0
  have cov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm red.2.2.1
  have cov0 := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0
  have line0 : ∀ u ∈ Ico 0 vStar, (u,vStar) ∈ D₀ ∧ Ω0 (u,vStar)=Ω0 (u,vStar) ∧
      r0 (u,vStar)=r0 (u,vStar) ∧ φ0Dev (u,vStar)=φ0Dev (u,vStar) := by
    intro u hu
    exact ⟨by rw [hD₀Dom]; exact ⟨⟨hu.1,hu.2.le,hvStar.2.le⟩,hu.2⟩,rfl,rfl,rfl⟩
  have normL := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm red.2.2.2
  have norm0 := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm00 line0
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have eqr : ∀ u ∈ Ico (-vStar) 0, barPull r0 vStar r (u,0) = barPull r0 vStar r0 (u,0) := by
    intro u hu
    linarith [(normL.1 u hu).2,(norm0.1 u hu).2]
  have eqphi : ∀ u ∈ Ico (-vStar) 0, barPull r0 vStar phi (u,0) = barPull r0 vStar φ0Dev (u,0) := by
    intro u hu
    simpa only [barPull,zero_add] using (red.2.2.2 _ (hf.mapsTo_inv hu)).2.2.2
  intro u hu
  let z := incomingInverse r0 vStar u
  have hz : z ∈ Ico 0 vStar := hf.mapsTo_inv hu
  have hp := (red.2.2.2 z hz).1
  have hp0 := (line0 z hz).1
  have hmap : barMap r0 vStar (z,vStar) = (u,0) := by
    simp only [barMap,hf.rightInvOn hu,sub_self,z]
  have hpQ : (z,vStar) ∈ domainOfDependence (vStar/2) \ {(vStar,vStar)} := by
    refine ⟨⟨hz.1,hz.2.le,by linarith⟩,?_⟩
    intro he
    exact hz.2.ne (congrArg Prod.fst he)
  have hdv := bpRed_partialV hvStar.1 hvStar.2 hD₀Dom hm0 lam hm red.1.1 red.1.2.2.1 hpQ
  have hcL := (cov.2 (z,vStar) hp le_rfl).2.2.1
  have hc0 := (cov0.2 (z,vStar) hp0 le_rfl).2.2.1
  rw [hmap] at hcL hc0
  have hvEq := hcL.trans (hdv.trans hc0.symm)
  have hgEq : barG r0 vStar D O r (u,0) = barG r0 vStar D₀ Ω0 r0 (u,0) := by
    have hO : barO r0 vStar O (u,0)=barO r0 vStar Ω0 (u,0) := by
      dsimp only [barO,barPull]
      rw [zero_add,(red.2.2.2 z hz).2.1]
    dsimp only [barG,renormLapse]
    rw [hO,hvEq]
  have huEq := incoming_trace_partialU
    (cov.1.2.2.2.1.differentiableOn (by norm_num))
    (cov0.1.2.2.2.1.differentiableOn (by norm_num))
    (fun t ht => (normL.1 t ht).1) (fun t ht => (norm0.1 t ht).1) eqr hu
  have hpEq := incoming_trace_partialU
    (cov.1.2.2.2.2.1.differentiableOn (by norm_num))
    (cov0.1.2.2.2.2.1.differentiableOn (by norm_num))
    (fun t ht => (normL.1 t ht).1) (fun t ht => (norm0.1 t ht).1) eqphi hu
  refine ⟨(normL.1 u hu).1,by linarith [(normL.1 u hu).2],
    by linarith [(norm0.1 u hu).2],hgEq,huEq,?_,hvEq,?_⟩
  · rw [eqr u hu,hpEq]
  · rw [hcL,hdv]
    exact hNotrap _ hp0

end CriticalCollapse.BpChainC.General
