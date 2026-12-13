module

public import CriticalCollapse.Proofs.Ria279.B15Kernels
public import CriticalCollapse.Proofs.Ria279.B15Weights

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory Ri211 Rij276

/-- RI-GAPS-B L129–133, equation (2.1.2): the explicit nonnegative
majorant of the difference of the logarithmic lapse wave equations.
A is C_1 and B is C_13 in that source. -/
noncomputable def ribB15Majorant (d Λ C A B : ℝ) (r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  B*r p*|p.1|^(d-1)*|p.2|^(-d) +
  A*(r p)^2*|p.1|^(d-3/2)*|p.2|^(-d-1/2) +
  A*B*(r p)^3*(|p.1|^(d-1/2)*|p.2|^(-d-1/2))^2*|p.2| +
  (|Λ|/2)*C*(|p.1|/|p.2|)^d

/-- Graph node RIB-B15, Step 2 (RI-GAPS-B L136–145): the full
explicit bulk majorant has the required uniform radius weight. -/
theorem ribB15_integral {u v d Λ C A B R : ℝ} {r : ℝ × ℝ → ℝ}
    (huv : u ≤ v) (hv : v < 0) (hd : 3/4 ≤ d)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrc : ContinuousOn (fun s => r (s,v)) (Icc u v))
    (hr : ∀ s ∈ Icc u v, 0 ≤ r (s,v) ∧ r (s,v) ≤ R)
    (hR : 0 ≤ R) (hRU : R ≤ |u|) (hgap : v-u ≤ 4*R)
    (hsmall : R^2*(|u|/|v|)^d ≤ 1) :
    IntervalIntegrable (fun s => ribB15Majorant d Λ C A B r (s,v)) volume u v ∧
    (∫ s in u..v, ribB15Majorant d Λ C A B r (s,v)) ≤
      ((4/3)*B+4*A+4*A*B+2*|Λ| *C)*R*(|u|^(d+1/2)*|v|^(-d-1/2)) := by
  let X := (|u|/|v|)^d
  let Z := |u|^(d-1/2)*|v|^(-d-1/2)
  let W := |u|^(d+1/2)*|v|^(-d-1/2)
  have hU : 0 < |u| := abs_pos.mpr (huv.trans_lt hv).ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hVU : |v| ≤ |u| := by rw [abs_of_neg hv,abs_of_neg (huv.trans_lt hv)]; linarith only [huv]
  obtain ⟨hUZ,hpow,hZV,hXW⟩ := ribB15_weights (d := d) hV hVU
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcub : R^4*Z^2*|v| ≤ R*W :=
    ribB15_cubic_weight hR hU.le hV.le hX hZ hRU hUZ hZV hsmall
  have cp (e : ℝ) := negative_segment_power_continuous (u := u) (e := e) hv
  have cx : ContinuousOn (fun s => (|s|/|v|)^d) (Icc u v) :=
    (continuous_abs.continuousOn.div_const _).rpow_const (fun s hs =>
      Or.inl (div_pos (abs_pos.mpr (hs.2.trans_lt hv).ne) hV).ne')
  have cm : ContinuousOn (fun s => ribB15Majorant d Λ C A B r (s,v)) (Icc u v) := by
    unfold ribB15Majorant
    simpa only [Pi.add_def,Pi.mul_def,Pi.pow_apply] using
      (((((hrc.const_mul B).mul (cp (d-1))).mul_const (|v|^(-d))).add
        ((((hrc.pow 2).const_mul A).mul (cp (d-3/2))).mul_const (|v|^(-d-1/2)))).add
        (((((hrc.pow 3).const_mul (A*B)).mul (((cp (d-1/2)).mul_const (|v|^(-d-1/2))).pow 2)).mul_const |v|))) |>.add
        (cx.const_mul ((|Λ|/2)*C))
  let N := fun s => B*R*|s|^(d-1)*|v|^(-d) +
    A*R^2*|s|^(d-3/2)*|v|^(-d-1/2) +
    A*B*R^3*Z^2*|v|+(|Λ|/2)*C*X
  have cn : ContinuousOn N (Icc u v) :=
    (((cp (d-1)).const_mul (B*R)).mul_const _ |>.add
      (((cp (d-3/2)).const_mul (A*R^2)).mul_const _)).add continuousOn_const |>.add continuousOn_const
  have hmn (s : ℝ) (hs : s ∈ Icc u v) : ribB15Majorant d Λ C A B r (s,v) ≤ N s := by
    have hk := c2phiE_kernel_mono hv (show 1/2 ≤ d by linarith only [hd])
      (show (s,v) ∈ CentreExt.centreTriangle u v from ⟨hs.1,hs.2,le_rfl⟩)
    have hr0 := (hr s hs).1
    have hrle := (hr s hs).2
    have hzle : |s|^(d-1/2)*|v|^(-d-1/2) ≤ Z := hk.2
    have hxle : (|s|/|v|)^d ≤ X := hk.1
    dsimp only [ribB15Majorant,N]
    gcongr
  refine ⟨cm.intervalIntegrable_of_Icc (μ := volume) huv,?_⟩
  have hi1 := (cp (d-1)).intervalIntegrable_of_Icc (μ := volume) huv
  have hi2 := (cp (d-3/2)).intervalIntegrable_of_Icc (μ := volume) huv
  have hm := intervalIntegral.integral_mono_on huv (cm.intervalIntegrable_of_Icc (μ := volume) huv)
    (cn.intervalIntegrable_of_Icc (μ := volume) huv) hmn
  have heN : (∫ s in u..v, N s) =
      B*R*|v|^(-d)*(∫ s in u..v, |s|^(d-1)) +
      A*R^2*|v|^(-d-1/2)*(∫ s in u..v, |s|^(d-3/2)) +
      (v-u)*(A*B*R^3*Z^2*|v|+(|Λ|/2)*C*X) := by
    have eq : N = fun s => (B*R*|v|^(-d))*|s|^(d-1)+
      (A*R^2*|v|^(-d-1/2))*|s|^(d-3/2)+(A*B*R^3*Z^2*|v|+(|Λ|/2)*C*X) := by
      funext s; dsimp only [N]; ring
    rw [eq,intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (ribB15_power_integrals huv hv hd).1
    (show 0 ≤ B*R*|v|^(-d) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (ribB15_power_integrals huv hv hd).2
    (show 0 ≤ A*R^2*|v|^(-d-1/2) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ A*B*R^3*Z^2*|v|+(|Λ|/2)*C*X by positivity)
  have h1W := mul_le_mul_of_nonneg_left hXW (show 0 ≤ (4/3)*B*R by positivity)
  have h2W := mul_le_mul_of_nonneg_right hRU (show 0 ≤ 4*A*R*Z by positivity)
  have h3W := mul_le_mul_of_nonneg_left hcub (show 0 ≤ 4*A*B by positivity)
  have h4W := mul_le_mul_of_nonneg_left hXW (show 0 ≤ 2*|Λ| *C*R by positivity)
  have h1' : B*R*|v|^(-d)*(∫ s in u..v, |s|^(d-1)) ≤ (4/3)*B*R*W := by
    apply h1.trans
    calc
      _ = (4/3)*B*R*X := by dsimp only [X]; rw [← hpow]; ring
      _ ≤ _ := h1W
  have h2' : A*R^2*|v|^(-d-1/2)*(∫ s in u..v, |s|^(d-3/2)) ≤ 4*A*R*W := by
    apply h2.trans
    calc
      _ = R*(4*A*R*Z) := by dsimp only [Z]; ring
      _ ≤ |u| *(4*A*R*Z) := h2W
      _ = _ := by rw [show |u| *(4*A*R*Z) = 4*A*R*(|u| *Z) by ring,hUZ]
  rw [heN] at hm
  dsimp only [W,X,Z] at hm h1' h2' h3 h3W h4W
  nlinarith only [hm,h1',h2',h3,h3W,h4W]

end CriticalCollapse.Ria279
