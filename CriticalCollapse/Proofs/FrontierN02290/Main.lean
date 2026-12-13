module

public import CriticalCollapse.Proofs.CondRR_64_B2.CommonRange
public import CriticalCollapse.Proofs.Skel.RR_64_B
public import CriticalCollapse.Proofs.Skel.RR_64_B2
import CriticalCollapse.Proofs.CondRR_64_B.Assembly
import CriticalCollapse.Proofs.FrontierSIDES.Source
import CriticalCollapse.Proofs.FrontierW70.Main

@[expose] public section

namespace CriticalCollapse.FrontierN02290

open Set B0 Cond Elem NCData RrChainB RrChainC Rrx294

/-- Graph node RR-64-B2 (Theorem C23, ). The first-strip
estimates hold on the common B1 and SIDES range with the real-index cap,
with one estimate constant for every admissible `eta`. -/
theorem rr64b2 : CriticalCollapse.Skel.RR_64_B2 :=
  Cond.RR_64_B2_of_skel FrontierW70.rr64b2Seam (@FrontierSIDES.rr64b2Sides_source)

/-- Graph node RR-64-B (Prop. 4.1 re-run). The corrected first-strip
construction, estimates and seam traces hold on the audited umbrella range. -/
theorem rr64b : CriticalCollapse.Skel.RR_64_B :=
  Cond.RR_64_B_of_skel rr64b2 FrontierW70.rr64b2Seam

/-- Graph node RR-64-B2 (Theorem C23), restricted to the intersection
of the B1 range and the landed SIDES range. -/
theorem rr64b2OnCommonRange :
    ∀ (n : ℕ) (Λ : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0),
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
      let B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
      rr64B2_conclusionOnRange n Λ (min B1.choose U) (min B1.choose_spec.2.choose e) C :=
  rr64B2_on_common_range FrontierW70.rr64b2Seam

end CriticalCollapse.FrontierN02290
