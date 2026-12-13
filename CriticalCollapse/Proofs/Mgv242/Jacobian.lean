module

public import CriticalCollapse.Proofs.Mgv242.Bounds
public import CriticalCollapse.Proofs.Ms237.Shrink

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
  {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1) (ha2 : a ≤ 2 * ρ₀)
include hd hΛ hDp hv hu hρ₀ hm ha2

/-- Sharpened Gronwall-type bound: `|𝐯 - 1| ≤ 2|Λ| r_*²/δ`, with `r_* = r(u₀,a)`. -/
lemma volumeForm_sub_one_le {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) {s : ℝ}
    (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr) :
    |volumeForm hd hDp hv hu s r₀ - 1| ≤
      2 * |Λ| * r (u₀,a) ^ 2 / (1 - Elem.dataMass Λ R φd ρ₀) := by
  set δ := 1 - Elem.dataMass Λ R φd ρ₀ with hδdef
  have hδ : 0 < δ := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).1
  have ha : 0 < a := hu.1.trans_lt hu.2
  obtain ⟨h0, h1, h2⟩ := volumeForm_bounds hd hΛ hDp hv hu hρ₀ hm ha2 hr ha hs
  have hrstar : 0 ≤ r (u₀,a) :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1
  have hmono_u := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
  have hsa : s ≤ Mg155.uB D r a := by
    obtain ⟨t, ht, rfl⟩ := hs
    exact hmono_u ⟨hu.1.trans ht.1.1, ht.2.le⟩ ⟨ha.le, le_rfl⟩ ht.2.le
  have hwidth := mgDomain_timeWidth hd hΛ hDp hu
  have hge : Mg155.uB D r u₀ ≤ s := by
    obtain ⟨t, ht, rfl⟩ := hs
    exact hmono_u ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans ht.1.1, ht.2.le⟩ ht.1.1
  have hK : 0 ≤ |Λ| * r (u₀,a) / δ := by positivity
  have : s - Mg155.uB D r u₀ ≤ 2 * r (u₀,a) := by linarith
  rw [abs_of_nonpos (by linarith)]
  calc -(volumeForm hd hDp hv hu s r₀ - 1) = 1 - volumeForm hd hDp hv hu s r₀ := by ring
    _ ≤ |Λ| * r (u₀,a) / δ * (s - Mg155.uB D r u₀) := h2
    _ ≤ |Λ| * r (u₀,a) / δ * (2 * r (u₀,a)) := mul_le_mul_of_nonneg_left this hK
    _ = 2 * |Λ| * r (u₀,a) ^ 2 / δ := by ring

end

/-- Graph node MG-VOL (WCC2 l.1015-1026), ODE and bounds. In
the MG-CENTRE-REDUCTION setting of MG-SHRINK-1 (`D` maximal, `Λ < 0`, `ρ₀ ∈ (0,R]`,
`𝔪(φ_d,ρ₀) < 1`, `u* = a`, `δ := 1 - 𝔪(φ_d,ρ₀)`), for `u₀ ∈ [0,u*)` satisfying (S1)
`r_*(u₀) ≤ δ³/(2000(1+|Λ|))` (`r_* = r(u₀,u*)`), and every generator `χ_{u₀,r₀}` of `𝒟(u₀)`
(`r₀ ∈ [0,r_*]`) with its parameter interval of normalized times `s`: the volume form
`𝐯(s,r₀) = d/dr₀ r(χ_{u₀,r₀}(s))` (derivative within the set of initial radii of the
generators defined at `s`) satisfies `𝐯(u₀) = 1`, `d𝐯/ds = -(1/2)(∂_r γ̄)(χ(s)) 𝐯`
(`∂_r γ̄` the Bondi radial derivative within `Φ(Δ_p)`), and `|𝐯 - 1| ≤ 4|Λ|r_*²/δ ≤ 10⁻⁶`. -/
theorem mgVol_jacobian {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} a)
    (hvFirst : IsLeast {v | (a,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|))) :
    let hd := hmax.1
    let hcentre := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
    let hDp : Mg155.deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
    let hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q := fun q hq =>
      ((Mg155.mgReg_regularRegion hΛ hd hρ hm).2.2 q
        (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
    (∀ r₀ (hr : r₀ ∈ Icc 0 (r (u₀,a))),
      volumeForm hd hDp hv hu (Mg155.uB D r u₀) r₀ = 1 ∧
      ∀ s (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr),
        HasDerivWithinAt (fun s' => volumeForm hd hDp hv hu s' r₀)
          (-(1 / 2) * partialV (Cont180.bondiImage D r a) (Cont180.bondiGamBar D r a)
              (chi hd hDp hv hu r₀ hr s hs) * volumeForm hd hDp hv hu s r₀)
          (generatorTimes hd hDp hv hu r₀ hr) s ∧
        |volumeForm hd hDp hv hu s r₀ - 1| ≤ 4 * |Λ| * r (u₀,a) ^ 2 / δ) ∧
    4 * |Λ| * r (u₀,a) ^ 2 / δ ≤ 1 / 1000000 := by
  intro hd hcentre hDp hv
  have hreg := Mg155.mgReg_regularRegion hΛ hd hρ hm
  have hδ0 : 0 < δ := hδ ▸ hreg.1
  have hδ1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have ha2 : a ≤ 2 * ρ₀ := hcentre.2.2.2.2.1
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hr0 : 0 ≤ r (u₀,a) :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1
  have hnum := Ms237.shrink1_numerics hδ0 hδ1 hr0 hS1
  have hΛa := abs_nonneg Λ
  have hbound : 4 * |Λ| * r (u₀,a) ^ 2 / δ ≤ 1 / 1000000 := by
    have h1 : |Λ| * r (u₀,a) ^ 2 / δ ^ 2 ≤ 1 / 4000000 := hnum.2
    have e : 4 * |Λ| * r (u₀,a) ^ 2 / δ = 4 * δ * (|Λ| * r (u₀,a) ^ 2 / δ ^ 2) := by
      field_simp
    rw [e]
    have : 0 ≤ |Λ| * r (u₀,a) ^ 2 / δ ^ 2 := by positivity
    nlinarith
  refine ⟨fun r₀ hr => ⟨?_, fun s hs => ⟨?_, ?_⟩⟩, hbound⟩
  · have hs0 := generatorTimes_start hd hDp hv hu hr
    have h0 : r (u₀,u₀) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
    have hx : r₀ ∈ Icc (r (u₀,u₀)) (r (u₀,a)) := by rw [h0]; exact hr
    have hV := generatorV_spec hd hDp hv hu hr
    rw [volumeForm_eq hd hΛ hDp hv hu ⟨le_rfl, hu.2⟩ hx,
      ← generatorV_eq_sliceInverse hd hDp hv hu hr]
    exact div_self (hv _ (Mg155.mem_deltaP_iff.mpr ⟨hu.1, hV.1.1, hV.1.2, hu.2⟩)).ne'
  · exact volumeForm_hasDeriv hd hΛ hDp hv hu hr hs
  · have := volumeForm_sub_one_le hd hΛ hDp hv hu hρ hm ha2 hr hs
    rw [← hδ] at this
    refine this.trans ?_
    have : 0 ≤ |Λ| * r (u₀,a) ^ 2 / δ := by positivity
    have e : 4 * |Λ| * r (u₀,a) ^ 2 / δ = 2 * |Λ| * r (u₀,a) ^ 2 / δ +
        2 * (|Λ| * r (u₀,a) ^ 2 / δ) := by ring
    rw [e]
    linarith

end CriticalCollapse.Mgv242
