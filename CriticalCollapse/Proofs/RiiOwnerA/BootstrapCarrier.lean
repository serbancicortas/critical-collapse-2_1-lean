module

public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapEnergySublevels
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapAllOrders

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300 Riia291

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS2): RI together with a
closed source bootstrap region has unique within-domain derivatives, including
the degenerate corner on C, where the extra region is already contained in RI. -/
theorem riiBc_source_union_uniqueDiff {c Λ uIn u v : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hp : (u,v) ∈ regionII c Λ uIn)
    (hRI : UniqueDiffOn ℝ (regionI c Λ uIn))
    (hcurve : ∀ t ∈ Ico uIn 0, t < vCurve c Λ t) :
    UniqueDiffOn ℝ (regionI c Λ uIn ∪ regionIIBootXi c Λ uIn u v) := by
  have huC : u ≤ uCurve c Λ v :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1
  rcases lt_or_eq_of_le huC with hnd | hdeg
  · have hE := (regionIIBootXi_calculus hc hΛ hp hnd).1
    intro q hq
    rcases hq with hq | hq
    · exact (hRI q hq).mono subset_union_left
    · exact (hE q hq).mono subset_union_right
  · have he : regionIIBootXi c Λ uIn u v ⊆ regionI c Λ uIn := by
      intro q hq
      have hqu : q.1 = u := by linarith [hq.2.1, hq.2.2.1]
      have hvc : vCurve c Λ u = v := by
        rw [hdeg]
        exact Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hp.2.2.2
      have hqv : q.2 = v := by
        have h := hq.1.2.2.1
        change vCurve c Λ q.1 ≤ q.2 at h
        rw [hqu, hvc] at h
        linarith [hq.2.2.2]
      have hqC : q = (u,v) := Prod.ext hqu hqv
      rw [hqC]
      exact ⟨hp.1, hp.2.1, (hcurve u ⟨hp.1,hp.2.1⟩).le.trans hvc.le,
        by change v ≤ vCurve c Λ u; exact hvc.ge⟩
    simpa only [union_eq_self_of_subset_right he] using hRI

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2–6.3): the actual ambient
energy functionals equal the normalized source energies on the local
integration carrier. The proof transports the frozen derivatives on every
integration segment and handles collapsed intervals separately. -/
theorem bootstrapQII_energy_eq {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {D Q : Set (ℝ × ℝ)} {Ω r φ φa : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 (fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)) Q)
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn)
    (hPQ : regionIIRect n c Λ uIn p.1 (coordV n p.2) ⊆ Q) :
    let V := coordV n p.2
    let P := regionIIRect n c Λ uIn p.1 V
    let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
    bootstrapQII n c Λ D Q Ω r φ φa 0 p = |p.1| ^ (-delta1 n) *
      ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ (p.1,W) ^ 2) +
        regionIntegral n c Λ p.1 V (fun q => |q.1|⁻¹ * partialV P ψ q ^ 2)) ∧
    bootstrapQII n c Λ D Q Ω r φ φa 1 p = |p.1| ^ (-delta2 n) *
      (∫ t in p.1..uCurve c Λ (-|V| ^ (2*n)), |t| ^ (c ^ 2) * partialU P ψ (t,V) ^ 2) := by
  intro V P ψ
  have hn1 : 1 ≤ n := by omega
  have hpP : (p.1,V) ∈ regionIIV n c Λ uIn := ⟨p,hp,rfl⟩
  have hpG := (SmallB151.regionIIV_iff hn1 c Λ uIn (p.1,V)).1 hpP
  rcases lt_or_eq_of_le hpG.2.2.1 with hnd | hdeg
  · have H := SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd
    have heU (q : ℝ × ℝ) (hq : q ∈ P) : partialU P ψ q = partialU Q ψ q :=
      Model2.partialU_subset hPQ H.1 hq (hψ.differentiableOn (by norm_num) q (hPQ hq))
    have heV (q : ℝ × ℝ) (hq : q ∈ P) : partialV P ψ q = partialV Q ψ q :=
      Model2.partialV_subset hPQ H.1 hq (hψ.differentiableOn (by norm_num) q (hPQ hq))
    have hflux : (∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ (p.1,W) ^ 2) =
        ∫ W in coordV n (vCurve c Λ p.1)..V, partialV Q ψ (p.1,W) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro W hW
      have hpW := H.2.2.2.2 p.1 (by
        rw [uIcc_of_le (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le]
        exact ⟨le_rfl, (Eii303.regionIIRect_endpoints_lt hn hc hΛ hpP hnd).le⟩) W hW
      exact congrArg (fun x : ℝ => x ^ 2) (heV _ hpW)
    have hbulk := regionIntegral_congr_on hn hc hΛ hpP hnd
      (f := fun q => |q.1|⁻¹ * partialV P ψ q ^ 2)
      (g := fun q => |q.1|⁻¹ * partialV Q ψ q ^ 2)
      (fun q hq => by dsimp only; rw [heV q hq])
    have hin : (∫ t in p.1..uCurve c Λ (-|V| ^ (2*n)), |t| ^ (c ^ 2) * partialU P ψ (t,V) ^ 2) =
        ∫ t in p.1..uCurve c Λ (-|V| ^ (2*n)), |t| ^ (c ^ 2) * partialU Q ψ (t,V) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htP := H.2.2.2.1 V (by rw [uIcc_of_le hnd.le]; exact ⟨hnd.le, le_rfl⟩) t ht
      dsimp only
      rw [heU _ htP]
    constructor
    · change _ * _ = _ * _
      rw [hflux, hbulk]
    · change _ * _ = _ * _
      rw [hin]
  · have he := SmallB151.regionIIRect_degenerate hn hc hΛ hpP hdeg
    have hzero (f : ℝ × ℝ → ℝ) : regionIntegral n c Λ p.1 V f = 0 := by
      unfold regionIntegral
      rw [he.2, intervalIntegral.integral_same]
    constructor
    · change |p.1| ^ (-delta1 n) *
        ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV Q ψ (p.1,W) ^ 2) +
          regionIntegral n c Λ p.1 V (fun q => |q.1|⁻¹ * partialV Q ψ q ^ 2)) = _
      rw [hzero, hzero, hdeg, intervalIntegral.integral_same, intervalIntegral.integral_same]
    · change _ * _ = _ * _
      rw [he.2, intervalIntegral.integral_same, intervalIntegral.integral_same]

end CriticalCollapse.RiiOwnerA
