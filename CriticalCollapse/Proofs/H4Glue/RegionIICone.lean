module

public import CriticalCollapse.Proofs.H4Glue.DomainTransport
public import CriticalCollapse.Proofs.H4Glue.FourthExtraction

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Upg277 Filter Topology

/-- Graph node H4-RII (H4-CHECK L165–204): the full fixed-cone
fourth-scalar estimate from the exact R1F-INIT boundary bound and the
physical source-integral conclusion of H4-RII#exponent-bookkeeping.
Transport, lower products, division by sqrt(r), and agreement between
frozen and classical within-cone jets are proved here. The smooth
B0-SOL input is on the actual domain; no rectangular extension is used.
The R1F-U restriction remains explicit, and constants precede V. -/
theorem h4Rii_of_inputs {D : Set (ℝ × ℝ)} {Λ a u UF A E K : ℝ}
    {n : ℕ} {Ω r φ : ℝ × ℝ → ℝ} {curve : ℝ → ℝ}
    (hn : 4 ≤ n) (ha : -1 ≤ a) (ha0 : a < 0)
    (_hR1FU : -UF ≤ u) (_hUF : 0 < UF)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hB0SOL : IsDoubleNullSolution 5 Λ D Ω r φ)
    (hD : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, 0 < r p)
    (hcone : ∀ x ∈ Ico a 0, (u,x) ∈ D)
    (hcurve : ∀ x ∈ Ico a 0, u ≤ curve x)
    (hray : ∀ x ∈ Ico a 0, ∀ t ∈ Icc u (curve x), (t,x) ∈ D)
    (hB0REG41_r : ContDiffOn ℝ 4 (fun x => r (u,x)) (Icc a 0))
    (hB0REG41_phi : ContDiffOn ℝ 3 (fun x => φ (u,x)) (Icc a 0))
    (hB0IN41_pos : ∀ x ∈ Icc a 0, 0 < r (u,x))
    (hR1FINIT : ∀ x ∈ Ico a 0,
      |((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (curve x,x)| ≤
        A*|x|^((n:ℝ)-4))
    (hH4Bookkeeping : ∀ x ∈ Ico a 0,
      (∫ t in u..curve x, |((partialV D)^[3]
        (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,x)|) ≤
          E*(K+|x|^(h4RiiBeta n))) :
    ∃ C_u : ℝ, 0 < C_u ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 (fun v => φ (u,v)) (Icc a 0) x| ≤
        C_u*(1+|x|^(min (0:ℝ) (h4RiiBeta n))) := by
  let f := fun x => φ (u,x)
  let s := fun x => Real.sqrt (r (u,x))
  let F := fun p => Real.sqrt (r p)*partialV D φ p
  let q := fun t x => ((partialV D)^[3]
    (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,x)
  let initial := fun x => ((partialV D)^[3] F) (curve x,x)
  have hunique : UniqueDiffOn ℝ D := hB0SOL.2.1
  have hφ4 : ContDiffOn ℝ 4 φ D := hB0SOL.2.2.2.2.1.of_le (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r D := hB0SOL.2.2.2.1.of_le (by norm_num)
  have hset (x : ℝ) (hx : x ∈ Ico a 0) : Ico a 0 =ᶠ[𝓝 x] Icc a 0 := by
    filter_upwards [Iio_mem_nhds hx.2] with y hy
    apply propext
    exact ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,hy⟩⟩
  have hfneg : ContDiffOn ℝ 4 f (Ico a 0) :=
    hφ4.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have htrace (x : ℝ) (hx : x ∈ Ico a 0) :
      ((partialV D)^[3] F) (u,x) =
        iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x := by
    have ht := h4Rii_transport_trace hunique (uniqueDiffOn_Ico a 0) hr3 hφ4 hr hcone hx
    change ((partialV D)^[3] F) (u,x) =
      iteratedDerivWithin 3 (fun v => s v*derivWithin f (Ico a 0) v) (Ico a 0) x at ht
    rw [ht]
    have he : EqOn (fun v => s v*derivWithin f (Ico a 0) v)
        (fun v => s v*derivWithin f (Icc a 0) v) (Ico a 0) := by
      intro y hy
      exact congrArg (fun z => s y*z) (derivWithin_congr_set (f := f) (hset y hy))
    rw [iteratedDerivWithin_congr he hx]
    exact congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℝ) ℝ => M (fun _ => 1))
      (iteratedFDerivWithin_congr_set (𝕜 := ℝ) (hset x hx) 3)
  have htransport : ∀ x ∈ Ico a 0,
      iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x =
        initial x+∫ t in u..curve x, q t x := by
    intro x hx
    rw [← htrace x hx]
    exact h4Rii_domain_transport hB0SOL hr hD (hcurve x hx) (hray x hx)
  exact h4Rii_fourth_of_transport ha ha0 (by exact_mod_cast hn) hA hE hK
    ((hB0REG41_r.of_le (by norm_num)).sqrt (fun x hx => (hB0IN41_pos x hx).ne'))
    hB0REG41_phi (fun x hx => Real.sqrt_pos.mpr (hB0IN41_pos x hx))
    (fun x hx => (hfneg x hx).congr_set (hset x hx)) hcurve htransport hR1FINIT hH4Bookkeeping

/-- Graph nodes H4-RII/H4-GLUE (H4-CHECK L196–204,259–262):
the pointwise Region II exponent is exactly the exponent consumed by
pasting: minus 9/23 at n=4 and zero for every integer n at least five. -/
theorem h4Rii_bound_for_pasting {n : ℕ} {a : ℝ} {f : ℝ → ℝ}
    (hn : 4 ≤ n)
    (hH4RII : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 f (Icc a 0) x| ≤
        C*(1+|x|^(min (0:ℝ) (h4RiiBeta n)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 f (Icc a 0) x| ≤
        C*(1+|x|^(CextO.forwardHolderExponent n-1)) := by
  obtain ⟨C,hC,hbound⟩ := hH4RII
  exact ⟨C,hC.le,by simpa only [h4Rii_source_exponent hn] using hbound⟩

end CriticalCollapse.H4Glue
