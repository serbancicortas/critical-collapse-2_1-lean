module

public import CriticalCollapse.Proofs.H4Glue.NativeChart
public import CriticalCollapse.Proofs.H4Glue.CenterNormalization

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-RII, source initial-data supply (H4-CHECK L169;
BRANCH-ZERO L160–184,408–422): the existing background SOL, chart,
centre and MONO clauses imply the full frozen native centre datum.
Every scalar and lapse normal jet is derived from the equations. -/
theorem h4Rii_background_centerData {n : ℕ} (hn : 4 ≤ n) {Λ uin V0 : ℝ}
    (huin : uin < 0) (hV0 : 0 < V0)
    {Ω r φ Ωuv ruv φuv : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (B0.b0P n uin V0) Ω r φ)
    (hsoluv : IsDoubleNullSolution 3 Λ (B0.b0D uin) Ωuv ruv φuv)
    (hchart : ∀ q ∈ B0.b0D uin,
      r (B0.toUV n q)=ruv q ∧ φ (B0.toUV n q)=φuv q ∧
      Ω (B0.toUV n q)=2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1)*Ωuv q)
    (hcentre : ∀ u ∈ Ico uin 0,
      r (u,B0.b0VGamma n u)=0 ∧
      hawkingMass Λ (B0.b0P n uin V0) Ω r (u,B0.b0VGamma n u)=0 ∧
      φ (u,B0.b0VGamma n u) = -Elem.b0c n*Real.log (-u) ∧
      partialV (B0.b0D uin) ruv (u,u)=1/2)
    (hmono : ∀ q ∈ B0.b0D uin,
      partialV (B0.b0D uin) ruv q = 1/2+|Λ|/2*
        (∫ t in q.1..q.2, Ωuv (t,q.2)*ruv (t,q.2)) ∧
      1/2 ≤ partialV (B0.b0D uin) ruv q ∧ (q.2-q.1)/2 ≤ ruv q) :
    HasCenterData (B0.b0D uin) (phiCenterLog (Elem.b0c n)) Ωuv ruv φuv := by
  apply h4Rii_centerData_of_normalized_solution hsoluv
  · intro u hu
    exact (differentiableAt_const (-Elem.b0c n)).mul
      (differentiableAt_id.neg.log (neg_ne_zero.mpr hu.2.ne))
  · intro p hp hlt
    exact (by linarith only [hlt] : 0 < (p.2-p.1)/2).trans_le (hmono p hp).2.2
  · intro u hu
    have hp : (u,u) ∈ B0.b0D uin := ⟨hu.1,le_rfl,hu.2⟩
    have hr := (hchart (u,u) hp).1
    have hf := (hchart (u,u) hp).2.1
    have hm := h4Rii_native_mass (Λ := Λ) hn huin hV0
      (hsol.2.2.2.1.differentiableOn (by norm_num))
      (fun q hq => ⟨(hchart q hq).1,(hchart q hq).2.2⟩) hp
    have hc := hcentre u hu
    exact ⟨hr.symm.trans hc.1,hm.trans hc.2.1,hf.symm.trans hc.2.2.1,hc.2.2.2⟩

end CriticalCollapse.H4Glue
