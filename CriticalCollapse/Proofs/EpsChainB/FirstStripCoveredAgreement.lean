module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set GammaCe Geom LocRi191

/-- RR-64-B2-SIDES and RIIE1-E (RR-64-B-C23 §2). Two developments
covering the same compact first-strip past agree there when they
prescribe the same terminal radius and scalar and the same centre
datum. The outgoing constraint fixes the terminal lapse using its
normalization at the vertex. -/
theorem firstStrip_coveredDevelopments_eq {Λ uIn t x y z : ℝ}
    (hΛ : Λ < 0) (hu : uIn < t) (htx : t < x)
    {centre : ℝ → ℝ} {O₁ R₁ P₁ O₂ R₂ P₂ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn t y) (dataM uIn t y) centerLine centre O₁ R₁ P₁)
    (e : BackwardDevelopment 3 Λ (kM uIn t z) (dataM uIn t z) centerLine centre O₂ R₂ P₂)
    (hd : kM uIn t x ⊆ d.domain) (he : kM uIn t x ⊆ e.domain)
    (hSlope : ∀ v ∈ Icc t x, 0 < partialV e.domain e.radius (t,v))
    (hTrace : ∀ v ∈ Icc t x, d.radius (t,v) = e.radius (t,v) ∧
      d.scalar (t,v) = e.scalar (t,v)) :
    EqOn d.lapse e.lapse (kM uIn t x) ∧ EqOn d.radius e.radius (kM uIn t x) ∧
      EqOn d.scalar e.scalar (kM uIn t x) := by
  let K := kM uIn t x
  have hCone (v : ℝ) (hv : v ∈ Icc t x) : (t,v) ∈ K :=
    ⟨hu.le,le_rfl,hv.1,hv.2⟩
  have hVertex := hCone t ⟨le_rfl,htx.le⟩
  have hdc := d.centre (t,t) ⟨hd hVertex,rfl⟩
  have hec := e.centre (t,t) ⟨he hVertex,rfl⟩
  let T : NonCollapsingSolutionData t x 0 Λ :=
    { domain := e.domain
      domainEps := d.domain
      OmegaSq := e.lapse
      OmegaEpsSq := d.lapse
      radius := e.radius
      radiusEps := d.radius
      phi := e.scalar
      phiEps := d.scalar
      hab := htx
      solution := e.solution
      solutionEps := d.solution
      cone := fun v hv => he (hCone v hv)
      coneEps := fun v hv => hd (hCone v hv)
      radius_data := fun v hv => (hTrace v hv).1
      scalar_data := fun v hv => by simpa only [sub_zero,one_mul] using (hTrace v hv).2
      dRadius_pos := hSlope
      Omega_vertex := hec.2.2.1
      OmegaEps_vertex := hdc.2.2.1
      dRadius_vertex := hec.2.1 }
  have hLapse (v : ℝ) (hv : v ∈ Icc t x) : d.lapse (t,v) = e.lapse (t,v) := by
    have hLog := gammaFormulaOnCEps_of_solutionData T hv
    have hDv := T.dRadius_eq hv
    dsimp only [T] at hLog hDv
    rw [hDv,sub_zero,one_pow,one_mul,zero_mul,zero_mul,add_zero] at hLog
    have hPos := hSlope v hv
    exact (div_left_inj' hPos.ne').mp (Real.log_injOn_pos
      (div_pos (d.solution.2.2.2.2.2.1 _ (hd (hCone v hv))) hPos)
      (div_pos (e.solution.2.2.2.2.2.1 _ (he (hCone v hv))) hPos) hLog)
  have hK := gtContU_uniqueDiff_kM hu htx
  have centreRows {X : ℝ} {O R P : ℝ × ℝ → ℝ}
      (f : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine centre O R P)
      (hf : K ⊆ f.domain) (s : ℝ) (hs : s ∈ Icc uIn t) :
      f.radius (s,s) = 0 ∧ partialV K f.radius (s,s) = 1/2 ∧
      f.lapse (s,s) = 1 ∧ f.scalar (s,s) = centre s := by
    have hsK : (s,s) ∈ K := ⟨hs.1,hs.2,le_rfl,hs.2.trans htx.le⟩
    have hc := f.centre (s,s) ⟨hf hsK,rfl⟩
    have hv := Model2.partialV_subset hf hK hsK
      (f.solution.2.2.2.1.differentiableOn (by norm_num) _ (hf hsK))
    exact ⟨hc.1,hv.trans hc.2.1,hc.2.2⟩
  exact Bnc181.bnc04p_core hΛ hu htx
    (gtContU_solution_two (Model2.isDoubleNullSolution_mono d.solution hd hK))
    (gtContU_solution_two (Model2.isDoubleNullSolution_mono e.solution he hK))
    (fun p hp hoff => d.positive p (hd hp) hoff)
    (fun p hp hoff => e.positive p (he hp) hoff)
    (fun s hs => (centreRows d hd s hs).1) (fun s hs => (centreRows e he s hs).1)
    (fun s hs => (centreRows d hd s hs).2.1) (fun s hs => (centreRows e he s hs).2.1)
    (fun s hs => (centreRows d hd s hs).2.2.1) (fun s hs => (centreRows e he s hs).2.2.1)
    (fun s hs => (centreRows d hd s hs).2.2.2) (fun s hs => (centreRows e he s hs).2.2.2)
    (fun v hv => ⟨hLapse v hv,hTrace v hv⟩)

end CriticalCollapse.EpsChainB
