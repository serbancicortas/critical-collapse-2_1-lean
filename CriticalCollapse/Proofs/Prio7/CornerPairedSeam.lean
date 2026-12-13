module

public import CriticalCollapse.Proofs.Prio7.CornerRadialJets
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull Gt36 Calc BdBondi

/-- RR-65-6 (L.2570, L.2686; BDFAM-CLOSE §2.5).
A physical seam jet can be evaluated in either of the two outgoing
gauges using the ambient two-dimensional within-domain derivatives,
including the single-point outgoing fibre at the terminal cone. -/
theorem rr656_cornerPairedSeam
    {E B₁ B₂ D₁ D₂ : Set (ℝ × ℝ)} {I J₁ J₂ K₁ K₂ : Set ℝ}
    {χ₁ χ₁i χ₂ χ₂i : ℝ → ℝ} {Λ : ℝ}
    {Ω r φ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : B₁ ⊆ E) (h₂ : B₂ ⊆ E)
    (hs : IsDoubleNullSolution 3 Λ E Ω r φ)
    (hD₁ : UniqueDiffOn ℝ B₁) (hD₂ : UniqueDiffOn ℝ B₂)
    (hv : ∀ q ∈ E, 0 < partialV E r q)
    (R₁ : IsNullReparam 4 id id χ₁ χ₁i I I J₁ K₁ B₁ D₁)
    (R₂ : IsNullReparam 4 id id χ₂ χ₂i I I J₂ K₂ B₂ D₂)
    (hr₁ : ∀ q ∈ B₁, r₁ (q.1,χ₁ q.2) = r q)
    (hr₂ : ∀ q ∈ B₂, r₂ (q.1,χ₂ q.2) = r q)
    (hφ₁ : ∀ q ∈ B₁, φ₁ (q.1,χ₁ q.2) = φ q)
    (hφ₂ : ∀ q ∈ B₂, φ₂ (q.1,χ₂ q.2) = φ q)
    (hΩ₁ : ∀ q ∈ B₁, Ω₁ (q.1,χ₁ q.2) = Ω q/(derivWithin id I q.1*derivWithin χ₁ J₁ q.2))
    (hΩ₂ : ∀ q ∈ B₂, Ω₂ (q.1,χ₂ q.2) = Ω q/(derivWithin id I q.1*derivWithin χ₂ J₂ q.2))
    {p : ℝ × ℝ} (hp₁ : p ∈ B₁) (hp₂ : p ∈ B₂) :
    let q₁ := (p.1,χ₁ p.2)
    let q₂ := (p.1,χ₂ p.2)
    (∀ j ≤ 2,
      (radial D₁ r₁)^[j] (bondiGamma D₁ Ω₁ r₁) q₁ =
        (radial D₂ r₂)^[j] (bondiGamma D₂ Ω₂ r₂) q₂) ∧
    (∀ j ≤ 2,
      (radial D₁ r₁)^[j] (bondiGammabar D₁ r₁) q₁ =
        (radial D₂ r₂)^[j] (bondiGammabar D₂ r₂) q₂) ∧
    (∀ j ≤ 2, (radial D₁ r₁)^[j] φ₁ q₁ = (radial D₂ r₂)^[j] φ₂ q₂) ∧
    (∀ j ≤ 1, (radial D₁ r₁)^[j] (partialU D₁ φ₁) q₁ =
      (radial D₂ r₂)^[j] (partialU D₂ φ₂) q₂) := by
  intro q₁ q₂
  have transport {B D : Set (ℝ × ℝ)} {J K : Set ℝ} {χ χi : ℝ → ℝ}
      {O R P : ℝ × ℝ → ℝ}
      (hBE : B ⊆ E) (hB : UniqueDiffOn ℝ B)
      (C : IsNullReparam 4 id id χ χi I I J K B D)
      (hR : ∀ z ∈ B, R (z.1,χ z.2) = r z)
      (hP : ∀ z ∈ B, P (z.1,χ z.2) = φ z)
      (hO : ∀ z ∈ B, O (z.1,χ z.2) =
        Ω z/(derivWithin id I z.1*derivWithin χ J z.2))
      (hp : p ∈ B) :
      (∀ j ≤ 2, (radial D R)^[j] (bondiGamma D O R) (p.1,χ p.2) =
        (radial E r)^[j] (bondiGamma E Ω r) p) ∧
      (∀ j ≤ 2, (radial D R)^[j] (bondiGammabar D R) (p.1,χ p.2) =
        (radial E r)^[j] (bondiGammabar E r) p) ∧
      (∀ j ≤ 2, (radial D R)^[j] P (p.1,χ p.2) = (radial E r)^[j] φ p) ∧
      (∀ j ≤ 1, (radial D R)^[j] (partialU D P) (p.1,χ p.2) =
        (radial E r)^[j] (partialU E φ) p) := by
    have hSB := Model2.isDoubleNullSolution_mono hs hBE hB
    have hRV (z : ℝ × ℝ) (hz : z ∈ B) : partialV B r z = partialV E r z :=
      Model2.partialV_subset hBE hB hz (hs.2.2.2.1.differentiableOn (by norm_num) z (hBE hz))
    have hRU (z : ℝ × ℝ) (hz : z ∈ B) : partialU B r z = partialU E r z :=
      Model2.partialU_subset hBE hB hz (hs.2.2.2.1.differentiableOn (by norm_num) z (hBE hz))
    have hPU (z : ℝ × ℝ) (hz : z ∈ B) : partialU B φ z = partialU E φ z :=
      Model2.partialU_subset hBE hB hz (hs.2.2.2.2.1.differentiableOn (by norm_num) z (hBE hz))
    have hV (z : ℝ × ℝ) (hz : z ∈ B) : 0 < partialV B r z :=
      (hRV z hz).symm ▸ hv z (hBE hz)
    have hId (z : ℝ × ℝ) (hz : z ∈ B) : derivWithin id I z.1 = 1 :=
      (hasDerivWithinAt_id _ _).derivWithin (C.hf.uniqueDiffOn _ (C.sub hz).1)
    have hGamma (z : ℝ × ℝ) (hz : z ∈ B) :
        bondiGamma D O R (z.1,χ z.2) = bondiGamma B Ω r z := by
      obtain ⟨hm,hInverse⟩ := C.mem_image hz
      have hL := (fields_eq_of_reparam C (by norm_num) hR hP hO hm).2.2
      have hRV' := (partials_r_of_reparam (k := 3) C (by norm_num) hB
        (hSB.2.2.2.1.of_le (by norm_num)) hR hz).2
      simp only [id_eq] at hRV' hL hInverse
      rw [hInverse,hId z hz,one_mul] at hL
      unfold bondiGamma
      rw [hL,hRV',mul_comm (Ω z)]
      exact mul_div_mul_left _ _ (C.hg.symm.derivWithin_pos (by norm_num)
        (C.hg.mapsTo (C.sub hz).2)).ne'
    have hGbar (z : ℝ × ℝ) (hz : z ∈ B) :
        bondiGammabar D R (z.1,χ z.2) = bondiGammabar B r z := by
      have hd := (partials_r_of_reparam (k := 3) C (by norm_num) hB
        (hSB.2.2.2.1.of_le (by norm_num)) hR hz).1
      simp only [id_eq,hId z hz,one_mul] at hd
      unfold bondiGammabar
      rw [hd]
    have hNphi (z : ℝ × ℝ) (hz : z ∈ B) :
        partialU D P (z.1,χ z.2) = partialU B φ z := by
      have hd := (partials_r_of_reparam (k := 3) C (by norm_num) hB
        (hSB.2.2.2.2.1.of_le (by norm_num)) hP hz).1
      simpa only [id_eq,hId z hz,one_mul] using hd
    have hBEreg := gt36_forward_regularity hSB hV
    have hEreg := gt36_forward_regularity hs hv
    have jet {f F fE : ℝ × ℝ → ℝ} {j : ℕ} (hj : j ≤ 2)
        (hF : ∀ z ∈ B, F (z.1,χ z.2) = f z) (hEq : EqOn f fE B)
        (hf : ContDiffOn ℝ 2 f B) (hfE : ContDiffOn ℝ 2 fE E) :
        (radial D R)^[j] F (p.1,χ p.2) = (radial E r)^[j] fE p := by
      have hOrder : (j+1 : ℕ) ≤ 4 := by omega
      have ha := rr656_radialIterate_reparam hB C hR (fun z hz => (hV z hz).ne') j
        (hSB.2.2.2.1.of_le (by exact_mod_cast hOrder)) (hf.of_le (by exact_mod_cast hj)) hF p hp
      have hb := rr656_radialIterate_restrict hBE hB hs.2.1 (fun z hz => (hv z hz).ne') j
        (hs.2.2.2.1.of_le (by exact_mod_cast hOrder)) (hfE.of_le (by exact_mod_cast hj)) hEq hp
      exact ha.trans hb
    refine ⟨fun j hj => jet hj hGamma ?_ (hBEreg.2.1.of_le (by norm_num))
        (hEreg.2.1.of_le (by norm_num)),
      fun j hj => jet hj hGbar ?_ (hBEreg.2.2.1.of_le (by norm_num))
        (hEreg.2.2.1.of_le (by norm_num)),
      fun j hj => jet hj hP (fun _ _ => rfl) (hBEreg.2.2.2.of_le (by norm_num))
        (hEreg.2.2.2.of_le (by norm_num)),
      fun j hj => jet (hj.trans (by norm_num)) hNphi hPU
        (contDiffOn_partialU hSB.2.2.2.2.1 hB) (contDiffOn_partialU hs.2.2.2.2.1 hs.2.1)⟩
    · intro z hz
      unfold bondiGamma
      rw [hRV z hz]
    · intro z hz
      unfold bondiGammabar
      rw [hRU z hz]
  obtain ⟨g₁,b₁,f₁,ν₁⟩ := transport h₁ hD₁ R₁ hr₁ hφ₁ hΩ₁ hp₁
  obtain ⟨g₂,b₂,f₂,ν₂⟩ := transport h₂ hD₂ R₂ hr₂ hφ₂ hΩ₂ hp₂
  exact ⟨fun j hj => (g₁ j hj).trans (g₂ j hj).symm,
    fun j hj => (b₁ j hj).trans (b₂ j hj).symm,
    fun j hj => (f₁ j hj).trans (f₂ j hj).symm,
    fun j hj => (ν₁ j hj).trans (ν₂ j hj).symm⟩

end CriticalCollapse.Prio7
