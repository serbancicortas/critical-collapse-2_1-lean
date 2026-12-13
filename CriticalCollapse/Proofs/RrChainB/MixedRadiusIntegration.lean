module

public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle
public import CriticalCollapse.Proofs.Rij276.SqrtCalculus

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull RiEps

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 section 2.4, coefficient
input): the mixed radius-difference bound integrates from the centre or
unchanged cone to both first radius-difference bounds. The only boundary
values are the corresponding zero jets. All derivatives use D. -/
theorem rr63Dc2I2_radiusFirstFromMixed {D : Set (ℝ × ℝ)}
    {dr r X : ℝ × ℝ → ℝ} {uE K : ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hdr : ContDiffOn ℝ 3 dr D)
    (huv : p.1 ≤ p.2) (huE : p.1 ≤ uE)
    (hsub : deltaTriangle uE p ⊆ D)
    (hpi : ∀ q ∈ deltaTriangle uE p, q ∈ closure (interior D))
    (hK : 0 ≤ K) (hr : 0 ≤ r p) (hX : 0 ≤ X p)
    (hgap : p.2-p.1 ≤ 4*r p)
    (hmono : ∀ q ∈ deltaTriangle uE p,
      0 ≤ r q ∧ r q ≤ r p ∧ 0 ≤ X q ∧ X q ≤ X p)
    (hmixed : ∀ q ∈ deltaTriangle uE p,
      |partialU D (partialV D dr) q| ≤ K*r q*X q)
    (hzU : partialU D dr (p.1,p.1) = 0)
    (hzV : partialV D dr (min p.2 uE,p.2) = 0) :
    |partialV D dr p| ≤ 4*K*(r p)^2*X p ∧
    |partialU D dr p| ≤ 4*K*(r p)^2*X p := by
  let b := min p.2 uE
  have hb : p.1 ≤ b := le_min huv huE
  have hsegU (s : ℝ) (hs : s ∈ Icc p.1 b) : (s,p.2) ∈ deltaTriangle uE p :=
    ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),le_rfl⟩
  have hsegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ deltaTriangle uE p :=
    ⟨le_rfl,huE,ht.1,ht.2⟩
  have hmajor (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) :
      |partialU D (partialV D dr) q| ≤ K*r p*X p := by
    exact (hmixed q hq).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hmono q hq).2.1 hK)
      (hmono q hq).2.2.2 (hmono q hq).2.2.1 (mul_nonneg hK hr))
  have hrv := contDiffOn_partialV (n := 2) hdr hD
  have hru := contDiffOn_partialU (n := 2) hdr hD
  have huvC := contDiffOn_partialU (n := 1) hrv hD
  have hvuC := contDiffOn_partialV (n := 1) hru hD
  have hIntU := (huvC.continuousOn.comp (by fun_prop)
    (fun s hs => hsub (hsegU s hs))).abs.intervalIntegrable_of_Icc (μ := volume) hb
  have hIntV := (hvuC.continuousOn.comp (by fun_prop)
    (fun t ht => hsub (hsegV t ht))).abs.intervalIntegrable_of_Icc (μ := volume) huv
  have hFTC_U := Energy2.integral_partialU_segment hD (hrv.of_le (by norm_num))
    (a := p.1) (b := b) (V := p.2)
    (by simpa only [uIcc_of_le hb] using fun s hs => hsub (hsegU s hs))
  have hFTC_V := Energy2.integral_partialV_segment hD (hru.of_le (by norm_num))
    (a := p.1) (b := p.2) (u := p.1)
    (by simpa only [uIcc_of_le huv] using fun t ht => hsub (hsegV t ht))
  rw [hzV,zero_sub] at hFTC_U
  rw [hzU,sub_zero] at hFTC_V
  have hBoundU := intervalIntegral.integral_mono_on (f := fun s => |partialU D (partialV D dr) (s,p.2)|)
    (g := fun _ => K*r p*X p) hb hIntU intervalIntegrable_const
    (fun s hs => hmajor (s,p.2) (hsegU s hs))
  have hBoundV := intervalIntegral.integral_mono_on (f := fun t => |partialV D (partialU D dr) (p.1,t)|)
    (g := fun _ => K*r p*X p) huv hIntV intervalIntegrable_const
    (fun t ht => by
      rw [← partialU_partialV_comm (hdr.of_le (by norm_num)) hD
        (hsub (hsegV t ht)) (hpi _ (hsegV t ht))]
      exact hmajor (p.1,t) (hsegV t ht))
  rw [intervalIntegral.integral_const] at hBoundU hBoundV
  simp only [smul_eq_mul] at hBoundU hBoundV
  have hlen : b-p.1 ≤ 4*r p := by
    have hh : b ≤ p.2 := min_le_left _ _
    linarith only [hh,hgap]
  have hnonneg : 0 ≤ K*r p*X p := by positivity
  have hmU := mul_le_mul_of_nonneg_right hlen hnonneg
  have hmV := mul_le_mul_of_nonneg_right hgap hnonneg
  constructor
  · calc
      _ = |∫ s in p.1..b, partialU D (partialV D dr) (s,p.2)| := by rw [hFTC_U,abs_neg]
      _ ≤ ∫ s in p.1..b, |partialU D (partialV D dr) (s,p.2)| :=
        intervalIntegral.abs_integral_le_integral_abs hb
      _ ≤ _ := hBoundU.trans (by nlinarith only [hmU])
  · calc
      _ = |∫ t in p.1..p.2, partialV D (partialU D dr) (p.1,t)| := by rw [hFTC_V]
      _ ≤ ∫ t in p.1..p.2, |partialV D (partialU D dr) (p.1,t)| :=
        intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ _ := hBoundV.trans (by nlinarith only [hmV])

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 section 2.4): the cubic
coefficient follows from the background radius errors, integrated mixed
radius differences and a division-free radius comparison. No quotient
is asserted at the centre. -/
theorem rr63Dc2I2_radiusCoefficient {p q pB qB r rE X B K : ℝ}
    (hr : 0 < r) (hcomp : r/3 ≤ rE) (hX : 0 ≤ X)
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hp : |pB-1/2| ≤ B*r^2*X) (hq : |qB+1/2| ≤ B*r^2*X)
    (hdp : |p-pB| ≤ 4*K*r^2*X) (hdq : |q-qB| ≤ 4*K*r^2*X) :
    (|p-1/2|+|q+1/2|)/rE ≤ (6*B+24*K)*r*X := by
  have hpe : |p-1/2| ≤ (B+4*K)*r^2*X := by
    calc
      _ = |(p-pB)+(pB-1/2)| := by congr 1; ring
      _ ≤ |p-pB|+|pB-1/2| := abs_add_le _ _
      _ ≤ _ := by linarith only [hp,hdp]
  have hqe : |q+1/2| ≤ (B+4*K)*r^2*X := by
    calc
      _ = |(q-qB)+(qB+1/2)| := by congr 1; ring
      _ ≤ |q-qB|+|qB+1/2| := abs_add_le _ _
      _ ≤ _ := by linarith only [hq,hdq]
  have hrE : 0 < rE := (by positivity : 0 < r/3).trans_le hcomp
  apply (div_le_iff₀ hrE).2
  have H := mul_le_mul_of_nonneg_left hcomp
    (show 0 ≤ (6*B+24*K)*r*X by positivity)
  nlinarith only [hpe,hqe,H]

end CriticalCollapse.RrChainB
