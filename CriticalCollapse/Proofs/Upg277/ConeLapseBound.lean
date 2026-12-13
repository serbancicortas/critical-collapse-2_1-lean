module

public import CriticalCollapse.Proofs.Upg277.ConeConstraintBound
public import CriticalCollapse.Proofs.Upg277.BottomSupBound
public import CriticalCollapse.Proofs.Upg277.ConeScalarBound
public import CriticalCollapse.Proofs.Cxt273.FarCone

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull YClass ZClass Cxt273 CextO2 BdBondi GtChain176
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual initial cone log-lapse
(619–622): the constraint supplies explicit third
sup and beta Holder caps affine in the original Y3 norm; coefficients
use only the Y cap, interval size and separation from zero. -/
theorem c3Upg_cone_lapse_bound {Λ R α v0 v1 M ell : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hα : 1/2 < α ∧ α < 1) (hv0 : 0 < v0) (hv : v0 < v1) (hvR : v1 ≤ 2*R)
    (hM : 0 ≤ M) (hNorm : yNorm α R d ≤ M) (hell : 1 ≤ ell) (hv1 : v1 ≤ ell) :
    let P := y3Norm α R d
    let H := ((v0/2)^(-(1/2:ℝ))+4*(v0/2)^(-α))/8
    (∀ v ∈ Icc v0 v1,
      |iteratedDerivWithin 3 (fun v => Real.log (Ω (0,v))) (Icc v0 v1) v| ≤
        4*M^2+2*ell*M^2+2*ell*M*P) ∧
    holderSemi1 (α-1/2) (Icc v0 v1)
      (iteratedDerivWithin 3 (fun v => Real.log (Ω (0,v))) (Icc v0 v1)) ≤
      ENNReal.ofReal (6*ell*M^2+(6*ell*M+6*ell^2*M+2*ell^2*M*H)*P) := by
  dsimp only
  let I := Icc v0 v1
  let f := fun v => φ (0,v)
  let w := fun v => Real.log (Ω (0,v))
  let P := y3Norm α R d
  let H := ((v0/2)^(-(1/2:ℝ))+4*(v0/2)^(-α))/8
  have hP : 0 ≤ P := y3Norm_nonneg
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hI := uniqueDiffOn_Icc hv
  have hcone : ∀ v ∈ I, (0,v) ∈ D := fun v hv' => hdev.2.2.2.2.1
    ⟨rfl,hv0.le.trans hv'.1,hv'.2.trans hvR⟩
  have hR : 0 < R := by linarith
  have hdata : EqOn f (fun v => d (v/2)) I := fun v hv' =>
    (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv0.le.trans hv'.1,hv'.2.trans hvR⟩).2
  have hf : ContDiffOn ℝ 3 f I := (Cext206.c3Upg_cone_regularity hdev hd.1 hv0.le hv hvR).1.snd.snd
  have hlow : ∀ x ∈ I, |derivWithin f I x| ≤ M ∧ |iteratedDerivWithin 2 f I x| ≤ M := by
    intro x hx
    have hder (j : ℕ) (hj : j ≤ 2) : |iteratedDerivWithin j f I x| ≤ M := by
      rw [iteratedDerivWithin_congr hdata hx,
        half_derivative_eq hR hv hv0.le hvR hd.1 (hj.trans (by norm_num)) x hx,abs_mul]
      have hb := abs_le_ckNorm (hd.1.of_le (by norm_num) : ContDiffOn ℝ 2 d (Icc 0 R)) hj
        (show x/2 ∈ Icc 0 R from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      have hc : ckNorm 2 R d ≤ M := (le_add_of_nonneg_right ySemi_nonneg).trans hNorm
      have hp : |(1/2:ℝ)^j| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left (hb.trans hc) (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hp hM).trans_eq (one_mul M))
    exact ⟨by simpa only [iteratedDerivWithin_one] using hder 1 (by norm_num),hder 2 le_rfl⟩
  have hω := hdev.2.2.2.2.2.1.2.2.1.log
    (fun p hp => (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p hp).ne')
  have hfirst : ∀ t ∈ I, derivWithin w I t = t*(derivWithin f I t)^2 := by
    intro t ht
    have hwv := Gt06b.gt06_partialV_eq_derivWithin_trace (hI t ht) (hω.of_le (by norm_num)) ht hcone
    have hpv := Gt06b.gt06_partialV_eq_derivWithin_trace (hI t ht)
      (hdev.2.2.2.2.2.1.2.2.2.2.1.of_le (by norm_num)) ht hcone
    rw [← hwv,ctxPersP1_coneLogLapse hdev ⟨hv0.le.trans ht.1,ht.2.trans hvR⟩,hpv]
  obtain ⟨hsup,hholder⟩ := c3Upg_cone_scalar_bound hdev hd ⟨by linarith only [hα.1],hα.2.le⟩ hv0 hv hvR
  have htop : ∀ x ∈ I, |iteratedDerivWithin 3 f I x| ≤ P := by
    intro x hx
    exact (hsup x hx).trans (by dsimp [P]; linarith [y3Norm_nonneg (α := α) (ℓ := R) (f := d)])
  have hpair : ∀ x ∈ I, ∀ y ∈ I,
      |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ (ell*H*P)*|x-y|^(α-1/2) := by
    have hbound : holderSemi1 α I (iteratedDerivWithin 3 f I) ≤ ENNReal.ofReal (H*P) := by
      convert hholder using 1
      dsimp [H,P,I,f]
      ring
    have hf := holder1_pairs_of_le (show 0 ≤ H*P by positivity) hbound
    have hh := c3Hol_edge_lower hell (show v1-v0 ≤ ell by linarith) (show 0 ≤ H*P by positivity)
      (by linarith only [hα.1]) (by linarith : α-1/2 ≤ α) hα.2.le hf
    simpa only [I,mul_assoc] using hh
  have hcoord : ∀ x ∈ I, |x| ≤ ell := fun x hx => by rw [abs_of_nonneg (hv0.le.trans hx.1)]; exact hx.2.trans hv1
  have hb := third_lapse_holder_bound hv (by linarith only [hα.1]) (by linarith only [hα.2])
    hell (by linarith : v1-v0 ≤ ell) hcoord hM hP (show 0 ≤ ell*H*P by positivity) hf hlow htop hpair hfirst
  constructor
  · intro x hx
    rw [third_lapse_formula hv hf hfirst x hx]
    have h1 := (hlow x hx).1
    have h2 := (hlow x hx).2
    have h3 := htop x hx
    have hxcoord := hcoord x hx
    have hh := (abs_add_le (4*derivWithin f I x*iteratedDerivWithin 2 f I x+
      2*x*(iteratedDerivWithin 2 f I x)^2) (2*x*derivWithin f I x*iteratedDerivWithin 3 f I x)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    simp only [abs_mul,abs_pow,show |(4:ℝ)|=4 by norm_num,show |(2:ℝ)|=2 by norm_num] at hh
    have hp1 : |derivWithin f I x| * |iteratedDerivWithin 2 f I x| ≤ M*M :=
      mul_le_mul h1 h2 (abs_nonneg _) hM
    have hp2 : |iteratedDerivWithin 2 f I x|^2 ≤ M^2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hp3 : |x| * |derivWithin f I x| * |iteratedDerivWithin 3 f I x| ≤ ell*M*P := by gcongr
    have hp4 : |x| * |iteratedDerivWithin 2 f I x|^2 ≤ ell*M^2 := by gcongr
    nlinarith
  · convert hb using 1
    dsimp [w,P,H]
    ring

end CriticalCollapse.Upg277
