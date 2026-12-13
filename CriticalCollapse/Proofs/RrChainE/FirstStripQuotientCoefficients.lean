module

public import CriticalCollapse.Proofs.RrChainE.FirstStripTransport

@[expose] public section
namespace CriticalCollapse.RrChainE

private theorem abs_radiusQuotient_sub {r rE d dE : ℝ} (hr : 0 < r) (hrE : 0 < rE) :
    |dE/rE-d/r| ≤ |dE-d|/rE+|d| * |rE-r|/(r*rE) := by
  rw [show dE/rE-d/r = (dE-d)/rE+d*(r-rE)/(r*rE) by field_simp; ring]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_div,abs_div,abs_mul,abs_of_pos hrE,abs_of_pos (mul_pos hr hrE),abs_sub_comm r rE]

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.5, (c2)–(c5)).
The radius quotient errors retain the difference of the two radii,
the exponential of the outgoing log-jet difference, and the inverse
chart factor. The two radii are strictly positive on the strip. -/
theorem rr64c1_quotientCoefficients {r rE ru ruE rv delta mu : ℝ}
    (hr : 0 < r) (hrE : 0 < rE) :
    let b := rv/r
    let bE := Real.exp delta*rv/rE
    let a := ru/r
    let aE := ruE/rE
    let W := |rv| * |Real.exp delta-1|/rE+|rv| * |rE-r|/(r*rE)
    |bE| = Real.exp delta * |rv|/rE ∧
    |bE-b| ≤ W ∧
    |mu⁻¹*bE-b| ≤ W+|mu⁻¹-1| * |bE| ∧
    |aE*mu⁻¹-a| ≤ |mu⁻¹| * (|ruE-ru|/rE+|ru| * |rE-r|/(r*rE))+
      |a| * |mu⁻¹-1| := by
  intro b bE a aE W
  have hB : |bE-b| ≤ W := by
    simpa only [bE,b,W,show Real.exp delta*rv-rv = rv*(Real.exp delta-1) by ring,abs_mul]
      using abs_radiusQuotient_sub (d := rv) (dE := Real.exp delta*rv) hr hrE
  have hA : |aE-a| ≤ |ruE-ru|/rE+|ru| * |rE-r|/(r*rE) :=
    abs_radiusQuotient_sub hr hrE
  refine ⟨?_,hB,?_,?_⟩
  · simp [bE,abs_div,abs_mul,abs_of_pos hrE]
  · rw [show mu⁻¹*bE-b = bE-b+(mu⁻¹-1)*bE by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add hB le_rfl)
  · rw [show aE*mu⁻¹-a = mu⁻¹*(aE-a)+a*(mu⁻¹-1) by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) le_rfl)

end CriticalCollapse.RrChainE
