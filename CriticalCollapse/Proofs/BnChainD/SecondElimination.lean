module

public import CriticalCollapse.Proofs.BnChainD.SecondForcingLimits
public import CriticalCollapse.Proofs.Elem.LoopBanach

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Filter Topology

/-- Graph node BNC09-06: eliminate Q1
from the actual two-row system and apply the landed composition
contraction directly to M. This gives convergence of BOTH second
jets from the single AXC2b composition certificate. The source
full-block resolvent helper remains available separately. -/
theorem bnc0906_second_elimination_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Pn Qn : ℕ → E →L[ℝ] E} {P Q : E →L[ℝ] E}
    {bMn bQn Mn Q1n : ℕ → E} {bM bQ M Q1 : E}
    (hP : Tendsto Pn atTop (𝓝 P)) (hQ : Tendsto Qn atTop (𝓝 Q))
    (hbM : Tendsto bMn atTop (𝓝 bM)) (hbQ : Tendsto bQn atTop (𝓝 bQ))
    (hbound : ∀ n, ‖(Pn n).comp (Qn n)‖ ≤ 1/2)
    (hMn : ∀ n, Mn n=Pn n (Q1n n)+bMn n)
    (hQn : ∀ n, Q1n n=Qn n (Mn n)+bQn n)
    (hM : M=P Q1+bM) (hQ1 : Q1=Q M+bQ) :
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
  have hr : M=(P.comp Q) M+(P bQ+bM) := by
    calc
      _ = P Q1+bM := hM
      _ = _ := by rw [hQ1,map_add]; exact add_assoc _ _ _
  have lm := (Elem.bnc09_04_loopBanach_converge
    (fun n => (Pn n).comp (Qn n)) (P.comp Q)
    (fun n => Pn n (bQn n)+bMn n) (P bQ+bM) M Mn
    (1/2) (1/2) 1 (by norm_num) hbound (by simpa only [pow_one] using hbound) lc lb hr hn).2
  refine ⟨lm,?_⟩
  have lq := ((appCont.tendsto (Q,M)).comp (hQ.prodMk_nhds lm)).add hbQ
  rw [← hQ1] at lq
  exact lq.congr' (Eventually.of_forall (fun n => (hQn n).symm))

end CriticalCollapse.BnChainD
