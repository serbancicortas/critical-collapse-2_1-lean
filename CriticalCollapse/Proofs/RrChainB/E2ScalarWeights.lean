module

public import CriticalCollapse.Proofs.RrChainB.SourceLogGamma

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-63-DC2-E2 §4.4: the scaled background scalar and the two outgoing
difference jets supply all four first- and second-scalar majorants in
the differentiated log-gamma equation. The small radius product is
used before applying the second-jet weight. -/
theorem rr63Dc2E2_scalarWeights
    {u V X r S H Q K eps F W T p pv pe pev ps psv a av : ℝ}
    (hV : 0 < V) (hr : 0 ≤ r) (hS : 0 ≤ S) (hH : H ∈ Set.Icc (0:ℝ) 1)
    (hQ : 1 ≤ Q) (hK : 1 ≤ K) (he : eps ∈ Set.Icc (0:ℝ) 1)
    (hF : 0 ≤ F) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hX : X*V = u) (hH2 : X*H^2 = 1)
    (hsmall : r*u*S ≤ W) (hsmallT : r^2*S*Q ≤ T)
    (hp : |p| ≤ F/V*H) (hpv : |pv| ≤ F*(V⁻¹^2*H+r/V*S))
    (ha : |a| ≤ F*eps*K*r^2/V*S*H*Q)
    (hav : |av| ≤ F*eps*K^2*r/V*S*Q)
    (hps : ps = (1-eps)*p) (hpsv : psv = (1-eps)*pv)
    (hpe : pe = ps+a) (hpev : pev = psv+av) :
    let C := F*(1+K*T+2*W)
    |pe| ≤ C/V*H ∧ |ps| ≤ C/V*H ∧
    |pev| ≤ C*K^2/V^2*H*Q ∧ |psv| ≤ C*K^2/V^2*H*Q := by
  intro C
  have hH0 := hH.1
  have he0 := he.1
  have he1 := he.2
  have hQ0 := zero_le_one.trans hQ
  have hK0 := zero_le_one.trans hK
  have hK2 : 1 ≤ K^2 := by nlinarith only [pow_le_pow_left₀ zero_le_one hK 2]
  have hs : 0 ≤ 1-eps := sub_nonneg.mpr he.2
  have hs1 : 1-eps ≤ 1 := by linarith only [he.1]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFC : F ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg hF (show 0 ≤ K*T+2*W by positivity)]
  have hsmallV : r*V*S ≤ W*H := by
    calc
      _ = (r*u*S)*H^2 := by rw [← hX]; linear_combination -(r*V*S)*hH2
      _ ≤ W*H^2 := by gcongr
      _ ≤ W*H := by
        apply mul_le_mul_of_nonneg_left _ hW
        nlinarith only [mul_nonneg hH.1 (sub_nonneg.mpr hH.2)]
  have hcoeff : r/V*S ≤ W/V^2*H := by
    have hh := mul_le_mul_of_nonneg_right hsmallV (show 0 ≤ (V^2)⁻¹ by positivity)
    convert hh using 1 <;> field_simp
  have ha' : |a| ≤ F*K*T/V*H := by
    calc
      _ ≤ (F*K/V*H)*eps*(r^2*S*Q) := ha.trans_eq (by ring)
      _ ≤ (F*K/V*H)*1*T := by gcongr
      _ = _ := by ring
  have hav' : |av| ≤ F*K^2*W/V^2*H*Q := by
    calc
      _ ≤ F*eps*K^2*(W/V^2*H)*Q := by
        exact hav.trans ((show F*eps*K^2*r/V*S*Q = F*eps*K^2*(r/V*S)*Q by ring).le.trans
          (by gcongr))
      _ ≤ F*1*K^2*(W/V^2*H)*Q := by gcongr
      _ = _ := by ring
  have ps0 : |ps| ≤ F/V*H := by
    rw [hps,abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hp
  have ps1 : |psv| ≤ F*(1+W)/V^2*H := by
    rw [hpsv,abs_mul,abs_of_nonneg hs]
    calc
      _ ≤ |pv| := mul_le_of_le_one_left (abs_nonneg _) hs1
      _ ≤ F*(V⁻¹^2*H+W/V^2*H) := hpv.trans (by gcongr)
      _ = _ := by field_simp
  have ps2 : |psv| ≤ F*(1+W)*K^2/V^2*H*Q := by
    apply ps1.trans
    calc
      _ ≤ (F*(1+W)/V^2*H)*K^2 := le_mul_of_one_le_right (by positivity) hK2
      _ ≤ ((F*(1+W)/V^2*H)*K^2)*Q := le_mul_of_one_le_right (by positivity) hQ
      _ = _ := by ring
  have hF2 : F*(1+W) ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg hF (show 0 ≤ K*T+W by positivity)]
  have hC1 : F*(1+K*T) ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg hF (show 0 ≤ 2*W by positivity)]
  have hC2 : F*(1+2*W) ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg hF (show 0 ≤ K*T by positivity)]
  refine ⟨?_,ps0.trans (by gcongr),?_,ps2.trans (by gcongr)⟩
  · rw [hpe]
    calc
      _ ≤ |ps|+|a| := abs_add_le _ _
      _ ≤ F/V*H+F*K*T/V*H := add_le_add ps0 ha'
      _ = (F*(1+K*T))/V*H := by ring
      _ ≤ C/V*H := by gcongr
  · rw [hpev]
    calc
      _ ≤ |psv|+|av| := abs_add_le _ _
      _ ≤ F*(1+W)*K^2/V^2*H*Q+F*K^2*W/V^2*H*Q := add_le_add ps2 hav'
      _ = (F*(1+2*W))*K^2/V^2*H*Q := by ring
      _ ≤ C*K^2/V^2*H*Q := by gcongr

end CriticalCollapse.RrChainB
