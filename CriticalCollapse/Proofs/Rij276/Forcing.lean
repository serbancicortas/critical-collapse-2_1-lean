module

public import CriticalCollapse.Proofs.Riabc272.GlobalRadius
public import CriticalCollapse.Proofs.Ri211.SourceForcing
public import CriticalCollapse.Proofs.Ri211.KernelAlgebra

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact CentreExt DoubleNull

/-- Paper L1129 (RR-63A-CLOSE L202): F in the wave equation for the
scalar difference, with the source radius errors and the exact Garfinkle
null derivatives. The reference derivatives are within D0. -/
noncomputable def scalarForcing (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ)
    (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  -((r p-radius p)/(2*radius p)+(partialU D r p+1/2))*partialV D0 (phi c) p +
    ((r p-radius p)/(2*radius p)-(partialV D r p-1/2))*partialU D0 (phi c) p

/-- Graph node RR-63A-C1, clause 6.2 (RR-63A-CLOSE L202–204):
the source's two minimum radius bounds give the exact forcing constant
four, by a scalar calculation. All displayed inputs are pointwise clauses
of the landed radius and Garfinkle estimates. -/
theorem rr63aC1_forcing_algebra {R RG e q p C U V d gU gV : ℝ}
    (hR : 0 ≤ R) (hRG : 0 < RG) (hC : 0 ≤ C)
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hd : 1/2 ≤ d)
    (hRU : R ≤ U) (hRRG : R ≤ 2*RG)
    (hp : |p| ≤ C*R^2*(U/V)^d)
    (hq : |q| ≤ C*min (R^2*(U/V)^d) (R*U))
    (he : |e| ≤ C*min (R^3*(U/V)^d) (R^2*U))
    (hgU : |gU| ≤ U⁻¹) (hgV : |gV| ≤ (U*V)^(-(1:ℝ)/2)) :
    |-(e/(2*RG)+q)*gV+(e/(2*RG)-p)*gU| ≤ 4*C*R*(U/V)^d := by
  have hX : 0 ≤ (U/V)^d := Real.rpow_nonneg (by positivity) _
  have he1 := he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
  have he2 := he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  have hq2 := hq.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  have hquot1 : |e/(2*RG)| ≤ C*R^2*(U/V)^d := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*RG)]
    apply (div_le_iff₀ (by positivity : 0 < 2*RG)).2
    have hm := mul_le_mul_of_nonneg_left hRRG (show 0 ≤ C*R^2*(U/V)^d by positivity)
    nlinarith only [he1,hm]
  have hquot2 : |e/(2*RG)| ≤ C*R*U := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*RG)]
    apply (div_le_iff₀ (by positivity : 0 < 2*RG)).2
    have hm := mul_le_mul_of_nonneg_left hRRG (show 0 ≤ C*R*U by positivity)
    nlinarith only [he2,hm]
  have hP : |e/(2*RG)+q| ≤ 2*C*R*U :=
    (abs_add_le _ _).trans (by linarith only [hquot2,hq2])
  have hQ : |e/(2*RG)-p| ≤ 2*C*R^2*(U/V)^d :=
    (abs_sub _ _).trans (by linarith only [hquot1,hp])
  have hratio : 1 ≤ U/V := (one_le_div hV).2 hVU
  have hsqrt : Real.sqrt (U/V) ≤ (U/V)^d := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hratio hd
  have h1 := mul_le_mul hP hgV (abs_nonneg _) (by positivity : 0 ≤ 2*C*R*U)
  have h2 := mul_le_mul hQ hgU (abs_nonneg _) (by positivity : 0 ≤ 2*C*R^2*(U/V)^d)
  have hk : U*(U*V)^(-(1:ℝ)/2) = Real.sqrt (U/V) := (riaEs_kernel_algebra (d := d) hU hV).2.2
  have h1' : |e/(2*RG)+q| * |gV| ≤ 2*C*R*(U/V)^d := by
    calc
      _ ≤ 2*C*R*(U*(U*V)^(-(1:ℝ)/2)) := by nlinarith only [h1]
      _ = 2*C*R*Real.sqrt (U/V) := by rw [hk]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have h2' : |e/(2*RG)-p| * |gU| ≤ 2*C*R*(U/V)^d := by
    have hrdiv : R/U ≤ 1 := (div_le_one hU).2 hRU
    have hm := mul_le_mul_of_nonneg_left hrdiv (show 0 ≤ 2*C*R*(U/V)^d by positivity)
    have heq : 2*C*R^2*(U/V)^d*U⁻¹ = (2*C*R*(U/V)^d)*(R/U) := by ring
    rw [heq] at h2
    exact h2.trans (by simpa only [mul_one] using hm)
  have hh := abs_add_le (-(e/(2*RG)+q)*gV) ((e/(2*RG)-p)*gU)
  rw [abs_mul,abs_neg,abs_mul] at hh
  linarith only [hh,h1',h2']

/-- Graph node RR-63A-C1, forcing clause (RR-63A-CLOSE L202–204;
arXiv v1 L.1190): the actual source forcing has bound 4 C_0 r X^{c²}
on Region I, with no additional estimate premise. -/
theorem rr63aC1_forcing {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 →
      |scalarForcing (regionK (c^2) K uIn) r c p| ≤
        4*radiusConstant Λ (c^2)*r p*(|p.1|/|p.2|)^(c^2) := by
  have H := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hC : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg c],by nlinarith [sq_nonneg c]⟩
  intro p hp hlt
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  have hp0 : p ∈ D0 := ⟨hp.2.2.1,hv⟩
  have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hp.2.1,abs_of_neg hv]; linarith only [hp.2.2.1]
  obtain ⟨a,b,d,e,f,g,h,i,j⟩ := H p hp
  have hrU : r p ≤ |p.1| := by rw [abs_of_neg hp.2.1]; linarith only [g,hv,hp.2.1]
  have hrRG : r p ≤ 2*radius p := by dsimp [radius]; linarith only [g,hlt]
  have hRG : 0 < radius p := by dsimp [radius]; linarith only [hlt]
  have hg := riaEs_background_weights hcabs hp0
  exact rr63aC1_forcing_algebra (hpos p hp hlt).le hRG hC hU hV hVU
    (by linarith) hrU hrRG h i j hg.1 (by simpa only [abs_mul] using hg.2.1)

end CriticalCollapse.Rij276
