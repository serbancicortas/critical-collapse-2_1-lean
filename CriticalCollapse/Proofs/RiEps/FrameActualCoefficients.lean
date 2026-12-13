module

public import CriticalCollapse.Proofs.RiEps.FrameActualHigher

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the actual frame
coefficient and all corrections in cubic coordinate conversion are
controlled by its five ordered frame derivatives through order two.
No coordinate derivative estimate of the coefficient is assumed. -/
theorem bondiFrame_actual_coefficient_bounds
    {B : Set (ℝ × ℝ)} {b : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hclosure : B ⊆ closure (interior B))
    (hb : ContDiffOn ℝ 2 b B) {p : ℝ × ℝ} (hp : p ∈ B)
    {M : ℝ} (hM : 1 ≤ M) (hb0 : |b p| ≤ 1) :
    let N := fun g q => partialU B g q-b q*partialV B g q
    let K := fun q => partialU B b q+b q*partialV B b q
    let J := fun q => partialU B K q+K q*partialV B b q+
      (b q)^2*partialV B (partialV B b) q
    |partialV B b p| ≤ M → |partialV B (partialV B b) p| ≤ M →
    |N b p| ≤ M → |partialV B (N b) p| ≤ M → |N (N b) p| ≤ M →
    |K p| ≤ 3*M ∧ |partialV B K p| ≤ 5*M^2 ∧ |J p| ≤ 16*M^2 := by
  intro N K J hd hdd hn hdn hnn
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hM2 : M ≤ M^2 := by nlinarith only [mul_nonneg hM0 (sub_nonneg.mpr hM)]
  have hb1 : ContDiffOn ℝ 1 b B := hb.of_le (by norm_num)
  have hbu : ContDiffOn ℝ 1 (partialU B b) B := contDiffOn_partialU hb hB
  have hbv : ContDiffOn ℝ 1 (partialV B b) B := contDiffOn_partialV hb hB
  have hN : ContDiffOn ℝ 1 (N b) B := hbu.sub (hb1.mul hbv)
  have db := hb.differentiableOn (by norm_num) p hp
  have dbv := hbv.differentiableOn (by norm_num) p hp
  have dNb := hN.differentiableOn (by norm_num) p hp
  have heq : EqOn K (fun q => N b q+2*b q*partialV B b q) B :=
    fun q _ => by dsimp only [N,K]; ring
  have hdK := (dNb.hasFDerivWithinAt.add
    ((db.hasFDerivWithinAt.const_mul 2).mul dbv.hasFDerivWithinAt))
  have hDK := partialV_eq_of_hasFDerivWithinAt hdK (hB p hp)
  have hUK := partialU_eq_of_hasFDerivWithinAt hdK (hB p hp)
  change partialV B (fun q => N b q+2*b q*partialV B b q) p = _ at hDK
  change partialU B (fun q => N b q+2*b q*partialV B b q) p = _ at hUK
  have hfoldV (g : ℝ × ℝ → ℝ) : fderivWithin ℝ g B p (0,1) = partialV B g p := rfl
  have hfoldU (g : ℝ × ℝ → ℝ) : fderivWithin ℝ g B p (1,0) = partialU B g p := rfl
  simp only [add_apply,smul_apply,smul_eq_mul,hfoldV] at hDK
  simp only [add_apply,smul_apply,smul_eq_mul,hfoldU] at hUK
  have hk : |K p| ≤ 3*M := by
    rw [heq hp]
    calc
      _ ≤ |N b p|+|2*b p*partialV B b p| := abs_add_le _ _
      _ = |N b p|+2*|b p| *|partialV B b p| := by rw [abs_mul,abs_mul]; norm_num
      _ ≤ M+2*1*M := by gcongr
      _ = _ := by ring
  have hdk : |partialV B K p| ≤ 5*M^2 := by
    rw [partialV_congr heq hp,hDK]
    calc
      _ ≤ |partialV B (N b) p|+
          |2*b p*partialV B (partialV B b) p|+
          |partialV B b p*(2*partialV B b p)| := by
        have h1 := abs_add_le (partialV B (N b) p)
          (2*b p*partialV B (partialV B b) p+partialV B b p*(2*partialV B b p))
        have h2 := abs_add_le (2*b p*partialV B (partialV B b) p)
          (partialV B b p*(2*partialV B b p))
        linarith only [h1,h2]
      _ = |partialV B (N b) p|+2*|b p| *|partialV B (partialV B b) p|+
          2*|partialV B b p|^2 := by
        simp only [abs_mul]
        norm_num
        nlinarith only [sq_abs (partialV B b p)]
      _ ≤ M+2*1*M+2*M^2 := by gcongr
      _ ≤ _ := by nlinarith only [hM2]
  have hub : |partialU B b p| ≤ 2*M := by
    have he : partialU B b p = N b p+b p*partialV B b p := by dsimp only [N]; ring
    rw [he]
    calc
      _ ≤ |N b p|+|b p*partialV B b p| := abs_add_le _ _
      _ = |N b p|+|b p| *|partialV B b p| := by rw [abs_mul]
      _ ≤ M+1*M := by gcongr
      _ = _ := by ring
  have hun : |partialU B (N b) p| ≤ 2*M := by
    have he : partialU B (N b) p = N (N b) p+b p*partialV B (N b) p := by dsimp only [N]; ring
    rw [he]
    calc
      _ ≤ |N (N b) p|+|b p*partialV B (N b) p| := abs_add_le _ _
      _ = |N (N b) p|+|b p| *|partialV B (N b) p| := by rw [abs_mul]
      _ ≤ M+1*M := by gcongr
      _ = _ := by ring
  have hud : |partialU B (partialV B b) p| ≤ 2*M+M^2 := by
    have hc := bondiFrame_actual_commutator hB hclosure hb1 hb hp
    have he : partialU B (partialV B b) p =
        partialV B (N b) p+(partialV B b p)^2+
          b p*partialV B (partialV B b) p := by
      dsimp only at hc
      nlinarith only [hc]
    rw [he]
    calc
      _ ≤ |partialV B (N b) p|+|(partialV B b p)^2|+
          |b p*partialV B (partialV B b) p| := by
        have h1 := abs_add_le (partialV B (N b) p+(partialV B b p)^2)
          (b p*partialV B (partialV B b) p)
        have h2 := abs_add_le (partialV B (N b) p) ((partialV B b p)^2)
        linarith only [h1,h2]
      _ = |partialV B (N b) p|+|partialV B b p|^2+
          |b p| *|partialV B (partialV B b) p| := by rw [abs_pow,abs_mul]
      _ ≤ M+M^2+1*M := by gcongr
      _ = _ := by ring
  have huk : |partialU B K p| ≤ 12*M^2 := by
    rw [partialU_congr heq hp,hUK]
    calc
      _ ≤ |partialU B (N b) p|+|2*b p*partialU B (partialV B b) p|+
          |partialV B b p*(2*partialU B b p)| := by
        have h1 := abs_add_le (partialU B (N b) p)
          (2*b p*partialU B (partialV B b) p+partialV B b p*(2*partialU B b p))
        have h2 := abs_add_le (2*b p*partialU B (partialV B b) p)
          (partialV B b p*(2*partialU B b p))
        linarith only [h1,h2]
      _ = |partialU B (N b) p|+2*|b p| *|partialU B (partialV B b) p|+
          2*|partialV B b p| *|partialU B b p| := by simp only [abs_mul]; norm_num; ring
      _ ≤ 2*M+2*1*(2*M+M^2)+2*M*(2*M) := by gcongr
      _ ≤ _ := by nlinarith only [hM2]
  refine ⟨hk,hdk,?_⟩
  dsimp only [J]
  calc
    _ ≤ |partialU B K p|+|K p*partialV B b p|+
        |(b p)^2*partialV B (partialV B b) p| := by
      have h1 := abs_add_le (partialU B K p+K p*partialV B b p)
        ((b p)^2*partialV B (partialV B b) p)
      have h2 := abs_add_le (partialU B K p) (K p*partialV B b p)
      linarith only [h1,h2]
    _ = |partialU B K p|+|K p| *|partialV B b p|+
        |b p|^2*|partialV B (partialV B b) p| := by rw [abs_mul,abs_mul,abs_pow]
    _ ≤ 12*M^2+(3*M)*M+1^2*M := by gcongr
    _ ≤ _ := by nlinarith only [hM2]

end CriticalCollapse.RiEps
