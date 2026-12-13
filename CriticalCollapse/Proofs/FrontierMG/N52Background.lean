module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.Hyp51Source
public import CriticalCollapse.Proofs.Hyp51.Order45
public import CriticalCollapse.Proofs.Prio5.PhysicalBackground
public import CriticalCollapse.Proofs.B0ChainA.ConsumedIn41

@[expose] public section
namespace CriticalCollapse.FrontierMG
open Set B0 B0x287 B0.Hyp51 Elem P51x289

/-- Graph node GT-CONT-N52, the k=3 background
instance. The same Region II extension supplies the source carrier,
the order-four and order-five identities, and the cone jet formulas. -/
theorem gtContN52_backgroundK3 (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C_H ≥ 1, ∀ uIn ∈ Ico (-U) 0,
    ∃ B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn,
      B.domain = toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn ∧
      OriginalOrder45 n Λ uIn B.radius (fun p => Real.log (B.lapse p)) B.scalar ∧
      (actualJetOn B.domain (Ico uIn 0) B.radius (fun p => Real.log (B.lapse p))
        B.scalar (fun u => (u,0))).Formulas Λ uIn ∧
      ∃ Ωp rp φp : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (b0D uIn) Ωp rp φp ∧
        HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ωp rp φp ∧
        ∀ p ∈ B0.regionII n Λ uIn,
          B.lapse (toUV n p) = 2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1)*Ωp p ∧
          B.radius (toUV n p) = rp p ∧ B.scalar (toUV n p) = φp p := by
  obtain ⟨UB,hUB,CI,hCI,CH,hCH,source⟩ :=
    B0ChainARecovery.b0Hyp51_source n hn Λ hΛ
  have hκ : 0 < kappaLN n (b0c n) Λ := by
    unfold kappaLN
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛR : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨UP,hUP,_,hCut⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  refine ⟨min UB UP,lt_min hUB hUP,max 1 CH,le_max_left _ _,?_⟩
  intro uIn huIn
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨by linarith [huIn.1,min_le_left UB UP],huIn.2⟩
  have huP : |uIn| ≤ UP := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,min_le_right UB UP]
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,Ω,r,φ,hΩV,hrV,hφV,hsol,hInputs,hRows⟩ :=
    source uIn huB
  obtain ⟨B,eD,eΩ,er,eφ⟩ := Prio5.physicalBackground_exists hn hΛ hκ hCH huIn.2
    Ω r φ hsol hInputs hRows
  have hm := original_order45 (by omega : 1 ≤ n) hΛ huIn.2 hInputs
  have hf := original_formulas (by omega : 1 ≤ n) hΛ huIn.2 hInputs
  refine ⟨B,eD,?_,?_,?_⟩
  · simpa only [er,eΩ,eφ] using hm
  · simpa only [eD,er,eΩ,eφ] using hf
  · obtain ⟨Ωp,rp,φp,_,hP,hsP,hData,_,_⟩ :=
      B0ChainA.b0Sol_glue_across_C_of_inputs n hn Λ CI hΛ hCI uIn huIn.2 (hCut uIn huP)
        ΩI rI φI ΩI rI φI ΩV rV φV h31 h41
    refine ⟨Ωp,rp,φp,hsP 2 le_rfl,hData,?_⟩
    intro p hp
    have htp := mem_image_of_mem (toUV n) hp
    obtain ⟨h₁,h₂,h₃⟩ := h41.2.2.1 p hp
    exact ⟨by rw [eΩ,hΩV htp,h₁,hP.1 hp],
      by rw [er,hrV htp,h₂,hP.2.1 hp],
      by rw [eφ,hφV htp,h₃,hP.2.2 hp]⟩

end CriticalCollapse.FrontierMG
