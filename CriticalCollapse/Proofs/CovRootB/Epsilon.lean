module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.BpTheta2.BPTheta

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- COVERING L.185–192, with the graph's R1F-U amendment: the seven
thresholds are chosen only after the background cone has been fixed. -/
noncomputable def epsilon (eps1 eps2 eps3 epsStar epsMG epsF : ℝ) : ℝ :=
  min (1 / 2) (min eps1 (min eps2 (min eps3 (min epsStar (min epsMG epsF)))))

/-- COVERING L.196–197: the negative datum, the common zero datum and the
unrestricted nonnegative BP family, on the same radial carrier. -/
noncomputable def family (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (rhoStar lam rho : ℝ) : ℝ :=
  if lam < 0 then negativeDatum (-lam) rho else BpTheta2.family phiZero rhoStar lam rho

/-- Graph node COV-EPS (COVERING L.183–200): positivity of the explicit
finite minimum and the exact definitions of the two parameter branches.
The analytic well-definedness of negativeDatum is the BN-DEF/BN-10 input. -/
theorem covEps_of_inputs {eps1 eps2 eps3 epsStar epsMG epsF rhoStar : ℝ}
    (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (h1 : 0 < eps1) (h2 : 0 < eps2) (h3 : 0 < eps3)
    (hBN05 : 0 < epsStar) (hMG_APP : 0 < epsMG) (hF : 0 < epsF) :
    let eps := epsilon eps1 eps2 eps3 epsStar epsMG epsF
    0 < eps ∧ eps ≤ 1 / 2 ∧ eps ≤ eps1 ∧ eps ≤ eps2 ∧ eps ≤ eps3 ∧
    eps ≤ epsStar ∧ eps ≤ epsMG ∧ eps ≤ epsF ∧
    (∀ lam ∈ Ioo (-eps) 0, family negativeDatum phiZero rhoStar lam = negativeDatum (-lam)) ∧
    family negativeDatum phiZero rhoStar 0 = phiZero ∧
    ∀ lam : ℝ, 0 ≤ lam → family negativeDatum phiZero rhoStar lam =
      BpTheta2.family phiZero rhoStar lam := by
  dsimp only
  have hp : 0 < epsilon eps1 eps2 eps3 epsStar epsMG epsF := by
    simp only [epsilon, lt_min_iff]
    exact ⟨by norm_num, h1, h2, h3, hBN05, hMG_APP, hF⟩
  have hb : ∀ a ∈ ({eps1, eps2, eps3, epsStar, epsMG, epsF} : Finset ℝ),
      epsilon eps1 eps2 eps3 epsStar epsMG epsF ≤ a := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [epsilon] <;> exact min_le_of_right_le (by simp)
  refine ⟨hp, min_le_left _ _, hb _ (by simp), hb _ (by simp), hb _ (by simp),
    hb _ (by simp), hb _ (by simp), hb _ (by simp), ?_, ?_, ?_⟩
  · intro lam hlam
    funext rho
    exact ite_eq_left hlam.2
  · funext rho
    simp [family, BpTheta2.family]
  · intro lam hlam
    funext rho
    exact ite_eq_right (not_lt.mpr hlam)

/-- Graph node COV-EPS (COVERING L.188–190): its elementary cone-dependent
thresholds are positive; epsilonStar and epsilonMG remain analytic predecessors. -/
theorem covEps_thresholds {u UF kappa Vsharp Vflat Cd Cc eta : ℝ}
    (hu : -1 < u) (hu0 : u < 0) (hUF : 0 < UF) (hUF1 : UF < 1)
    (hkappa : 0 < kappa) (hsharp : 0 < Vsharp) (hflat : 0 < Vflat)
    (hCd : 0 < Cd) (hCc : 0 < Cc) :
    0 < Elem.eps1 u ∧
    0 < kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd) ∧
    0 < kappa * Vflat * |u| ^ eta / (8 * Cc) ∧
    0 < 1 / Real.logb 2 (1 / UF) := by
  have huabs : 0 < |u| := abs_pos.mpr hu0.ne
  have huabs1 : |u| < 1 := by rw [abs_of_neg hu0]; linarith
  have hlog : 0 < Real.logb 2 (1 / |u|) :=
    Real.logb_pos (by norm_num) ((one_lt_div huabs).2 huabs1)
  have hlogF : 0 < Real.logb 2 (1 / UF) :=
    Real.logb_pos (by norm_num) ((one_lt_div hUF).2 hUF1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one_div_pos.mpr hlog
  · exact div_pos (mul_pos (mul_pos hkappa hsharp) (Real.rpow_pos_of_pos huabs _)) (by positivity)
  · exact div_pos (mul_pos (mul_pos hkappa hflat) (Real.rpow_pos_of_pos huabs _)) (by positivity)
  · exact one_div_pos.mpr hlogF

end CriticalCollapse.CovRootB
