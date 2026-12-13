module

public import CriticalCollapse.Proofs.Rii153.EnergyGeometry
public import CriticalCollapse.Proofs.RiiX2.Curve

@[expose] public section

namespace CriticalCollapse.Rii153

open Set RiiX2

/-- The coefficient of V_C(u) in the source (u,V) chart, obtained
from arXiv v1 L.1360 and L.1418–1423 by applying V(v)=-|v|^(1/(2n)). -/
noncomputable def sourceEnergyK (n : ℕ) (c Λ : ℝ) : ℝ :=
  curveK |Λ| (c ^ 2) ^ (1 / (2 * (n : ℝ)))

/-- The source matching curve V_C=V(v_C), arXiv v1 L.1477.
The exponent c²+2 is the source 1+alpha/c² for alpha=c²(c²+1). -/
noncomputable def sourceVC (n : ℕ) (c Λ x : ℝ) : ℝ :=
  -|-curveK |Λ| (c ^ 2) * |x| ^ (c ^ 2 + 2)| ^ (1 / (2 * (n : ℝ)))

/-- The source inverse matching curve u_C(V)=u_C(v(V)),
arXiv v1 L.1477 and L.1494, with v(V)=-|V|^(2n). -/
noncomputable def sourceUC (n : ℕ) (c Λ V : ℝ) : ℝ :=
  curveU |Λ| (c ^ 2) (-|V| ^ (2 * n))

/-- The integration region of arXiv v1 L.1553, in its explicit inequality
form. The regionII clauses are u_in<=u'<0 and V_C(u')<=V'<0;
the remaining inequalities are the characteristic truncation at (u,V). -/
def sourceEnergyRect (n : ℕ) (c Λ uIn u V : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ sourceVC n c Λ p.1 ≤ p.2 ∧ p.2 < 0 ∧
    u ≤ p.1 ∧ p.1 ≤ sourceUC n c Λ V ∧ p.2 ≤ V}

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1295–1297, L.1417–1423):
the source parameters imply the power-curve geometry range and exponent. -/
theorem source_energy_parameters {n : ℕ} (hn : 4 ≤ n) {c Λ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (hΛ : Λ < 0) :
    0 < sourceEnergyK n c Λ ∧ 0 < 2 - regionAlpha (c ^ 2) ∧
      2 - regionAlpha (c ^ 2) ≤ 1 ∧
      (c ^ 2 + 2) * (1 / (2 * (n : ℝ))) = 2 - regionAlpha (c ^ 2) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hq : 0 < c ^ 2 := by rw [hc]; exact div_pos (by linarith) (by linarith)
  have hq1 : c ^ 2 < 1 := by rw [hc]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hqlo : (3 : ℝ) / 4 ≤ c ^ 2 := by
    rw [hc]
    apply (le_div_iff₀ (by linarith : 0 < 2 * (n : ℝ))).2
    linarith
  refine ⟨Real.rpow_pos_of_pos (curveK_pos (abs_pos.mpr hΛ.ne)) _,
    sub_pos.mpr (regionAlpha_lt_two hq hq1),?_,?_⟩
  · dsimp [regionAlpha]
    nlinarith
  · rw [hc]
    dsimp [regionAlpha]
    field_simp
    ring

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1477–1482): the literal
source V_C agrees with the geometric power curve on u<=0. -/
theorem sourceVC_eq_energyCurve {n : ℕ} (hn : 4 ≤ n) {c Λ x : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (hΛ : Λ < 0) (hx : x ≤ 0) :
    sourceVC n c Λ x = energyCurve (sourceEnergyK n c Λ) (2 - regionAlpha (c ^ 2)) x := by
  have hK : 0 < curveK |Λ| (c ^ 2) := curveK_pos (abs_pos.mpr hΛ.ne)
  have hex := (source_energy_parameters hn hc hΛ).2.2.2
  unfold sourceVC energyCurve sourceEnergyK
  rw [abs_mul,abs_neg,abs_of_pos hK,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    Real.mul_rpow hK.le (Real.rpow_nonneg (abs_nonneg x) _),
    ← Real.rpow_mul (abs_nonneg x),hex,abs_of_nonpos hx]
  ring

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1477–1482): the literal
source u_C(V) agrees with the inverse of the geometric power curve. -/
theorem sourceUC_eq_energyInverse {n : ℕ} (hn : 4 ≤ n) {c Λ V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (hΛ : Λ < 0) (hV : V < 0) :
    sourceUC n c Λ V = energyInverse (sourceEnergyK n c Λ) (2 - regionAlpha (c ^ 2)) V := by
  obtain ⟨hK,hβ,hβ1,hex⟩ := source_energy_parameters hn hc hΛ
  have hK0 : 0 < curveK |Λ| (c ^ 2) := curveK_pos (abs_pos.mpr hΛ.ne)
  have hN : (0 : ℝ) < 2 * (n : ℝ) := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hq2 : 0 < c ^ 2 + 2 := by positivity
  have hpow : |V| ^ (2 * n) = |V| ^ (2 * (n : ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Real.rpow_natCast |V| (2*n)).symm
  unfold sourceUC curveU energyInverse sourceEnergyK
  rw [abs_neg,abs_of_nonneg (pow_nonneg (abs_nonneg V) _),hpow,
    Real.div_rpow (Real.rpow_nonneg (abs_nonneg V) _) hK0.le,
    ← Real.rpow_mul (abs_nonneg V),
    Real.div_rpow (by linarith : 0 ≤ -V) (Real.rpow_nonneg hK0.le _),
    ← Real.rpow_mul hK0.le,abs_of_neg hV]
  have he1 : 2 * (n : ℝ) * (1 / (c ^ 2 + 2)) = 1 / (2 - regionAlpha (c ^ 2)) := by
    rw [← hex]; field_simp
  have he2 : 1 / (2 * (n : ℝ)) * (1 / (2 - regionAlpha (c ^ 2))) = 1 / (c ^ 2 + 2) := by
    rw [← hex]; field_simp
  rw [he1,he2]

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration ( Q5, arXiv v1 L.1553):
the source integration carrier equals the concrete convex power domain.
No geometric facts about the source region are assumed as hypotheses. -/
theorem sourceEnergyRect_eq {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (hΛ : Λ < 0)
    (huIn : uIn ≤ u) (hV : V < 0) :
    sourceEnergyRect n c Λ uIn u V =
      energyDomain (sourceEnergyK n c Λ) (2 - regionAlpha (c ^ 2)) u V := by
  obtain ⟨hK,hβ,_,_⟩ := source_energy_parameters hn hc hΛ
  ext p
  constructor
  · intro hp
    refine ⟨hp.2.2.2.2.1,hp.2.1.le,?_,hp.2.2.2.2.2.2⟩
    rw [← sourceVC_eq_energyCurve hn hc hΛ hp.2.1.le]
    exact hp.2.2.1
  · intro hp
    have hp0 : p.1 < 0 := ((energyCurve_le_iff hK hβ hp.2.1 hV).1
      (hp.2.2.1.trans hp.2.2.2)).trans_lt (energyInverse_neg hK hV)
    refine ⟨huIn.trans hp.1,hp0,?_,hp.2.2.2.trans_lt hV,hp.1,?_,hp.2.2.2⟩
    · rw [sourceVC_eq_energyCurve hn hc hΛ hp0.le]
      exact hp.2.2.1
    · rw [sourceUC_eq_energyInverse hn hc hΛ hV]
      exact (energyCurve_le_iff hK hβ hp0.le hV).1 (hp.2.2.1.trans hp.2.2.2)

end CriticalCollapse.Rii153
