module

public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Section4.UCurve

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Power law for the matching curve.
/-- Graph node H4-RII#exponent-bookkeeping, curve substitution
(arXiv v1 L.1361–1362,1418; H4MG-CLOSE L17–19).
The actual frozen matching curve has an exact power law with a positive
coefficient depending only on n and |Lambda|. This derives the curve
comparison used by the physical integral theorem. -/
theorem h4Rii_curve_exact_power (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ V : ℝ,
      |uCurve (Elem.b0c n) Λ (-|V|^(2*n))| =
        c0*|V|^(4*(n:ℝ)^2/(6*(n:ℝ)-1)) := by
  let c := Elem.b0c n
  let α := alphaC c
  let z := zC c
  let c0 := (4:ℝ)^(-(c^2*z)/(c^2+α))*|Λ|^(-1/(c^2+α))
  have hΛ0 : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hc0 : 0 < c0 := by dsimp only [c0]; positivity
  have hnreal : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hcn : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := Elem.b0c_sq_eq n hn
  have hexp : ((2*n:ℕ):ℝ)*(c^2/(c^2+α)) = 4*(n:ℝ)^2/(6*(n:ℝ)-1) := by
    have hc2 : c^2 ≠ 0 := by
      have : 0 < c := Elem.b0Par_c_pos n hn
      positivity
    have hratio : c^2/(c^2+α) = 1/(c^2+2) := by
      dsimp only [α,alphaC]
      rw [show c^2+c^2*(c^2+1)=c^2*(c^2+2) by ring]
      field_simp [show c ≠ 0 from (Elem.b0Par_c_pos n hn).ne']
    rw [hratio,hcn]
    push_cast
    field_simp
    ring
  refine ⟨c0,hc0,?_⟩
  intro V
  have hpower : 0 ≤ |V|^(2*n) := pow_nonneg (abs_nonneg _) _
  change abs (-(c0*abs (-|V|^(2*n))^(c^2/(c^2+α)))) = _
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ c0*abs (-|V|^(2*n))^(c^2/(c^2+α))),
    abs_neg,abs_of_nonneg hpower,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg V),hexp]

end CriticalCollapse.C3Fwd
