module

public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.P51x289.Geometry

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- Graph node P53G-CONV, compact exhaustion (P52-GAPS L269–270):
classical regularity of the same field on every source closed compact
rectangle gives classical regularity on the full half-open exterior.
The incoming endpoint and both V edges stay in the carrier. -/
theorem p53gConv_contDiffOn_exterior {m : ℕ} {a T : ℝ} {f : ℝ × ℝ → ℝ}
    (hreg : ∀ ε₀ ∈ Ioo 0 (-a), ContDiffOn ℝ m f (exteriorAux a ε₀ T)) :
    ContDiffOn ℝ m f (exterior a T) := by
  intro p hp
  let ε₀ := -p.1/2
  have hε₀ : ε₀ ∈ Ioo 0 (-a) := by
    dsimp only [ε₀]
    constructor <;> linarith only [hp.1.1,hp.1.2]
  have hpK : p ∈ exteriorAux a ε₀ T :=
    ⟨⟨hp.1.1,by dsimp [ε₀]; linarith only [hp.1.2]⟩,hp.2⟩
  have hKnhds : exteriorAux a ε₀ T ∈ 𝓝[exterior a T] p := by
    have hn : {q : ℝ × ℝ | q.1 < -ε₀} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds
        (show p.1 < -ε₀ from by dsimp only [ε₀]; linarith only [hp.1.2])
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hn] with q hq hqu
    exact ⟨⟨hq.1.1,hqu.le⟩,hq.2⟩
  exact (hreg ε₀ hε₀ p hpK).mono_of_mem_nhdsWithin hKnhds

/-- Graph node P53G-CONV, equation gluing (P52-GAPS L269–270):
frozen solutions for the same fields on all closed compact rectangles
give a frozen solution on the entire exterior. Every within-domain
derivative is identified through restriction; no global equation is
assumed independently of the compact solutions. -/
theorem p53gConv_solution_on_exterior {k : ℕ} (hk : 2 ≤ k)
    {a T Λ : ℝ} (hT : 0 < T) {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : ∀ ε₀ ∈ Ioo 0 (-a), IsDoubleNullSolution k Λ (exteriorAux a ε₀ T) Ω r φ) :
    IsDoubleNullSolution k Λ (exterior a T) Ω r φ := by
  let E := exterior a T
  have hE : UniqueDiffOn ℝ E := (uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hT)
  have hΩ : ContDiffOn ℝ k Ω E :=
    p53gConv_contDiffOn_exterior (fun ε hε => (hsol ε hε).2.2.1)
  have hr : ContDiffOn ℝ (k+1:ℕ) r E :=
    p53gConv_contDiffOn_exterior (fun ε hε => (hsol ε hε).2.2.2.1)
  have hφ : ContDiffOn ℝ k φ E :=
    p53gConv_contDiffOn_exterior (fun ε hε => (hsol ε hε).2.2.2.2.1)
  have chooseK (p : ℝ × ℝ) (hp : p ∈ E) :
      ∃ ε₀ ∈ Ioo 0 (-a), p ∈ exteriorAux a ε₀ T := by
    refine ⟨-p.1/2,⟨by linarith only [hp.1.2],by linarith only [hp.1.1,hp.1.2]⟩,
      ⟨hp.1.1,by linarith only [hp.1.2]⟩,hp.2⟩
  have hpos (p : ℝ × ℝ) (hp : p ∈ E) : 0 < Ω p := by
    obtain ⟨ε,hε,hpK⟩ := chooseK p hp
    exact (hsol ε hε).2.2.2.2.2.1 p hpK
  have hΩ2 : ContDiffOn ℝ 2 Ω E := hΩ.of_le (by exact_mod_cast hk)
  have hr2 : ContDiffOn ℝ 2 r E := hr.of_le (by exact_mod_cast (show 2 ≤ k+1 by omega))
  have hφ2 : ContDiffOn ℝ 2 φ E := hφ.of_le (by exact_mod_cast hk)
  have hl2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) E := hΩ2.log (fun q hq => (hpos q hq).ne')
  have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹) E :=
    (hΩ2.of_le (by norm_num)).inv (fun q hq => (hpos q hq).ne')
  have hfluxU : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹*partialU E r q) E :=
    hΩinv.mul (Calc.contDiffOn_partialU hE hr2)
  have hfluxV : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹*partialV E r q) E :=
    hΩinv.mul (Calc.contDiffOn_partialV hE hr2)
  refine ⟨hk,hE,hΩ,hr,hφ,hpos,?_⟩
  intro p hp
  obtain ⟨ε₀,hε₀,hpK⟩ := chooseK p hp
  let K := exteriorAux a ε₀ T
  have hs := hsol ε₀ hε₀
  have hKE : K ⊆ E := fun q hq =>
    ⟨⟨hq.1.1,hq.1.2.trans_lt (neg_neg_of_pos hε₀.1)⟩,hq.2⟩
  have hK := hs.2.1
  have eU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f E) :
      EqOn (partialU K f) (partialU E f) K :=
    fun q hq => Model2.partialU_subset hKE hK hq
      (hf.differentiableOn (by norm_num) q (hKE hq))
  have eV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f E) :
      EqOn (partialV K f) (partialV E f) K :=
    fun q hq => Model2.partialV_subset hKE hK hq
      (hf.differentiableOn (by norm_num) q (hKE hq))
  have eUV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f E) :
      partialU K (partialV K f) p=partialU E (partialV E f) p := by
    rw [Calc.partialU_congr (eV hf) hpK]
    exact Model2.partialU_subset hKE hK hpK
      ((Calc.contDiffOn_partialV hE hf).differentiableOn one_ne_zero p hp)
  obtain ⟨e1,e2,e3,e4,e5⟩ := hs.2.2.2.2.2.2 p hpK
  refine ⟨?_,?_,?_,?_,?_⟩
  · rwa [eUV hφ2,eU hr2 hpK,eV hφ2 hpK,eV hr2 hpK,eU hφ2 hpK] at e1
  · rwa [eUV hr2] at e2
  · rwa [eUV hl2,eU hφ2 hpK,eV hφ2 hpK] at e3
  · have he : EqOn (fun q => (Ω q)⁻¹*partialU K r q)
        (fun q => (Ω q)⁻¹*partialU E r q) K :=
      fun q hq => by dsimp only; rw [eU hr2 hq]
    rw [Calc.partialU_congr he hpK,Model2.partialU_subset hKE hK hpK
      (hfluxU.differentiableOn one_ne_zero p hp),eU hφ2 hpK] at e4
    exact e4
  · have he : EqOn (fun q => (Ω q)⁻¹*partialV K r q)
        (fun q => (Ω q)⁻¹*partialV E r q) K :=
      fun q hq => by dsimp only; rw [eV hr2 hq]
    rw [Calc.partialV_congr he hpK,Model2.partialV_subset hKE hK hpK
      (hfluxV.differentiableOn one_ne_zero p hp),eV hφ2 hpK] at e5
    exact e5

end CriticalCollapse.C3Fwd
