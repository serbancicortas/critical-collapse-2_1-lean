module

public import CriticalCollapse.Proofs.RrChainA.ImprovedWeightedTransport
public import CriticalCollapse.Proofs.Ria279.ClippedMonotonicitySeven
public import CriticalCollapse.Proofs.Ria279.FifthGeometry
public import CriticalCollapse.Proofs.Rij276.ScalarFirst

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull Ria279 Rij276 CentreExt

/-- The improved first-derivative rows follow by transporting the
weighted wave equation and converting back to the physical scalar. -/
theorem r63b4_improvedFirstScalar {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u v seam d A B C : ℝ} (huv : u < v) (hus : u ≤ seam) (hv : v < 0)
    (hd : 1/2 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hT : clippedDelta7 u v seam ⊆ D) (hcl : clippedDelta7 u v seam ⊆ closure (interior D))
    (hcentre : ∀ p ∈ clippedDelta7 u v seam, p.1 = p.2 → r p = 0)
    (hz : ∀ p ∈ D, r p = 0 → f p = 0)
    (hrows : ∀ p ∈ clippedDelta7 u v seam,
      (p.2-p.1)/4 ≤ r p ∧
      partialU D r p ∈ Icc (-3/4) 0 ∧ partialV D r p ∈ Icc 0 (3/4)) :
    let W := fun q => Real.sqrt (r q)*f q
    let Z := fun q : ℝ × ℝ => |q.1|^(d-1/2)*|q.2|^(-d-1/2)
    (∀ p ∈ clippedDelta7 u v seam, |f p| ≤ 2*A*(r p)^3*Z p) →
    (∀ p ∈ clippedDelta7 u v seam, p.1 < p.2 →
      |partialU D (partialV D W) p| ≤ B*r p*Real.sqrt (r p)*Z p) →
    (seam < v → |partialV D W (seam,v)| ≤ C*(r (u,v))^2*Real.sqrt (r (u,v))*Z (u,v)) →
    |partialU D f (u,v)| ≤ (4*B+A)*(r (u,v))^2*Z (u,v) ∧
    |partialV D f (u,v)| ≤ (C+4*B+A)*(r (u,v))^2*Z (u,v) := by
  intro W Z hF hWave hcone
  let R := r (u,v)
  let Q := B*R*Real.sqrt R*Z (u,v)
  have hroot : (u,v) ∈ clippedDelta7 u v seam := ⟨le_rfl,le_min huv.le hus,le_rfl⟩
  have hR : 0 < R := by dsimp [R]; linarith only [huv,(hrows _ hroot).1]
  have hZ (p : ℝ × ℝ) : 0 ≤ Z p := by dsimp [Z]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hrU (p : ℝ × ℝ) (hp : p ∈ clippedDelta7 u v seam) :
      |partialU D r p| ≤ 3/4 :=
    abs_le.mpr ⟨by linarith only [(hrows p hp).2.1.1],(hrows p hp).2.1.2.trans (by norm_num)⟩
  have hrV (p : ℝ × ℝ) (hp : p ∈ clippedDelta7 u v seam) :
      |partialV D r p| ≤ 3/4 :=
    abs_le.mpr ⟨(by norm_num : -(3/4 : ℝ) ≤ 0).trans (hrows p hp).2.2.1,(hrows p hp).2.2.2⟩
  have hmon := r63b3srcClipped_radiusMonotone7 hus hD (hr.of_le (by norm_num)) hT
    (fun q hq => (hrows q hq).2.1.2) (fun q hq => (hrows q hq).2.2.1)
  have hkernel (q : ℝ × ℝ) (hq : q ∈ clippedDelta7 u v seam) : Z q ≤ Z (u,v) :=
    (c2phiE_kernel_mono hv hd ⟨hq.1,hq.2.1.trans (min_le_left _ _),hq.2.2⟩).2
  have hrad (q : ℝ × ℝ) (hq : q ∈ clippedDelta7 u v seam) : 0 ≤ r q := by
    linarith only [(hrows q hq).1,hq.2.1.trans (min_le_left q.2 seam)]
  have hlin (q : ℝ × ℝ) (hq : q ∈ clippedDelta7 u v seam) :
      |f q| ≤ (2*A*R^2*Z (u,v))*r q := by
    calc
      _ ≤ 2*A*(r q)^3*Z q := hF q hq
      _ = (2*A*(r q)^2*Z q)*r q := by ring
      _ ≤ _ := by
        have hh := hmon q hq
        have hZq := hkernel q hq
        have hRq := hrad q hq
        gcongr
  have hmix (q : ℝ × ℝ) (hq : q ∈ clippedDelta7 u v seam) (h : q.1 < q.2) :
      |partialU D (partialV D W) q| ≤ Q :=
    (hWave q hq h).trans (by
      have hh := hmon q hq
      have hZq := hkernel q hq
      have hRq := hrad q hq
      dsimp only [Q]
      gcongr)
  have htr := r63b4_improvedWeightedTransport huv.le hus (by norm_num : 0 ≤ (3/4 : ℝ))
    (show 0 ≤ 2*A*R^2*Z (u,v) by positivity) hD hr hf hT hcl
    (hcentre _ ⟨le_rfl,le_min le_rfl hus,huv.le⟩ rfl) hz
    (fun p hp => ⟨(hrows p hp).1,hlin p hp,hrU p hp,hrV p hp⟩) hmix
  have hEnd : |partialV D W (min v seam,v)| ≤ C*R^2*Real.sqrt R*Z (u,v) := by
    by_cases hAbove : seam < v
    · rw [min_eq_right hAbove.le]
      exact hcone hAbove
    have hBelow := le_of_not_gt hAbove
    have ht : (v,v) ∈ clippedDelta7 u v seam := ⟨huv.le,le_min le_rfl hBelow,le_rfl⟩
    have hh := sqrtProduct_partialV hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
      (hT ht) (hz _ (hT ht))
    have hzero := hcentre _ ht rfl
    rw [min_eq_left hBelow]
    change |partialV D (fun q => Real.sqrt (r q)*f q) (v,v)| ≤ _
    rw [hh,hzero,Real.sqrt_zero]
    simp only [zero_mul,mul_zero,div_zero,add_zero,abs_zero]
    positivity
  have hgap : v-u ≤ 4*R := by dsimp [R]; linarith only [(hrows _ hroot).1]
  have hlen := mul_le_mul_of_nonneg_right hgap hQ
  have hlen' := mul_le_mul_of_nonneg_right (sub_le_sub_right (min_le_left v seam) u) hQ
  have hwU := sqrtProduct_partialU hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
    (hT hroot) (hz _ (hT hroot))
  have hwV := sqrtProduct_partialV hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
    (hT hroot) (hz _ (hT hroot))
  have hbU : |partialU D W (u,v)| ≤ Real.sqrt R*(4*B*R^2*Z (u,v)) := by
    have hh := htr.1.trans hlen
    dsimp only [Q] at hh
    nlinarith only [hh]
  have hbV : |partialV D W (u,v)| ≤ Real.sqrt R*((C+4*B)*R^2*Z (u,v)) := by
    have hh := htr.2
    dsimp only [Q] at hh hlen hlen'
    nlinarith only [hh,hEnd,hlen,hlen']
  have hf0 : |f (u,v)| ≤ 2*A*R*(R^2*Z (u,v)) := by
    have hh := hF _ hroot
    change |f (u,v)| ≤ 2*A*R^3*Z (u,v) at hh
    nlinarith only [hh]
  have hPos : 0 ≤ R^2*Z (u,v) := by positivity
  have hS := Real.sqrt_pos.2 hR
  have hSq := Real.sq_sqrt hR.le
  have h1 := weighted_to_scalar_bound hS hSq hA hPos (hrU _ hroot) hf0 hwU hbU
  have h2 := weighted_to_scalar_bound hS hSq hA hPos (hrV _ hroot) hf0 hwV hbV
  constructor <;> (change _ ≤ _ * R^2 * Z (u,v); nlinarith only [h1,h2])

end CriticalCollapse.RrChainA
