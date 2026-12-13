module

public import CriticalCollapse.Proofs.BnChainD.SecondElimination
public import CriticalCollapse.Proofs.BnChainA.ResolventLimit

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Filter Topology

/-- Graph node BNC09-06: construct the
limiting two-row fixed point and prove convergence by eliminating
Q1. No limiting second derivative or reference fixed-point equation
is assumed; the only norm certificate is the proved composition bound. -/
theorem bnc0906_construct_second_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Pn Qn : ℕ → E →L[ℝ] E} {P Q : E →L[ℝ] E}
    {bMn bQn Mn Q1n : ℕ → E} {bM bQ : E}
    (hP : Tendsto Pn atTop (𝓝 P)) (hQ : Tendsto Qn atTop (𝓝 Q))
    (hbM : Tendsto bMn atTop (𝓝 bM)) (hbQ : Tendsto bQn atTop (𝓝 bQ))
    (hbound : ∀ n, ‖(Pn n).comp (Qn n)‖ ≤ 1/2)
    (hMn : ∀ n, Mn n=Pn n (Q1n n)+bMn n)
    (hQn : ∀ n, Q1n n=Qn n (Mn n)+bQn n) :
    ∃ M Q1 : E, M=P Q1+bM ∧ Q1=Q M+bQ ∧
      Tendsto Mn atTop (𝓝 M) ∧ Tendsto Q1n atTop (𝓝 Q1) := by
  have compCont : Continuous (fun z : (E →L[ℝ] E) × (E →L[ℝ] E) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  have appCont : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have lc := (compCont.tendsto (P,Q)).comp (hP.prodMk_nhds hQ)
  have lb := ((appCont.tendsto (P,bQ)).comp (hP.prodMk_nhds hbQ)).add hbM
  have hn (n : ℕ) : Mn n=((Pn n).comp (Qn n)) (Mn n)+(Pn n (bQn n)+bMn n) := by
    calc
      _ = Pn n (Q1n n)+bMn n := hMn n
      _ = _ := by rw [hQn n,map_add]; exact add_assoc _ _ _
  obtain ⟨M,hM,lM,_⟩ := BnChainA.bnc09RpLoc_resolvent_construct_limit
    (fun n => (Pn n).comp (Qn n)) (P.comp Q)
    (fun n => Pn n (bQn n)+bMn n) Mn (P bQ+bM)
    (1/2) (1/2) 1 (by norm_num) hbound (by simpa only [pow_one] using hbound) lc lb hn
  let Q1 := Q M+bQ
  have eqM : M=P Q1+bM := by
    dsimp only [Q1]
    rw [map_add]
    simpa only [ContinuousLinearMap.comp_apply,add_assoc] using hM
  obtain ⟨_,lQ⟩ := bnc0906_second_elimination_limit hP hQ hbM hbQ hbound hMn hQn eqM rfl
  exact ⟨M,Q1,eqM,rfl,lM,lQ⟩

end CriticalCollapse.BnChainD
