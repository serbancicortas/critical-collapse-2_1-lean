module

public import CriticalCollapse.Proofs.SmallB151.RegionIIInst
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set

theorem partial_zero_of_singleton {x : ℝ × ℝ} (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialU ({x} : Set (ℝ × ℝ)) f q = 0 ∧ partialV ({x} : Set (ℝ × ℝ)) f q = 0 := by
  have h : ¬ AccPt q (Filter.principal ({x} : Set (ℝ × ℝ))) := by
    rw [accPt_iff_nhds]
    intro hacc
    by_cases hq : q = x
    · obtain ⟨y, hy, hne⟩ := hacc univ Filter.univ_mem
      exact hne (hy.2.trans hq.symm)
    · obtain ⟨y, hy, -⟩ := hacc ({x}ᶜ) (isOpen_compl_singleton.mem_nhds hq)
      exact hy.1 hy.2
  constructor
  · simp [partialU, fderivWithin_zero_of_not_accPt h]
  · simp [partialV, fderivWithin_zero_of_not_accPt h]

theorem VC_strictMonoOn {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) :
    StrictMonoOn (fun x => coordV n (vCurve c Λ x)) (Iic 0) := by
  obtain ⟨K, hK, hKeq⟩ := VC_eq_neg n (by omega) c hcn Λ hΛ
  have hγ := two_sub_alphaC_mem n hn c hcn
  rw [show (fun x => coordV n (vCurve c Λ x)) = fun x => -(K * |x| ^ (2 - alphaC c)) from
    funext hKeq]
  exact strictMonoOn_negPow hK hγ.1

/-- Degenerate case `V = V_𝒞(u)` (the point lies on `𝒞`): `ℛ^II_{u,V}` is the single point
`(u,V)` and `u_𝒞(V) = u`. -/
theorem regionIIRect_degenerate {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn) (hdeg : coordV n (vCurve c Λ u) = V) :
    regionIIRect n c Λ uIn u V = {(u, V)} ∧ uCurve c Λ (-|V| ^ (2 * n)) = u := by
  have hn1 : 1 ≤ n := by omega
  have hc : c ^ 2 ≠ 0 := by
    rw [hcn]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_ne_zero <;> linarith
  have hsm := VC_strictMonoOn hn hcn hΛ
  obtain ⟨hu0, hu1, -, hV⟩ := (regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  have hbu : uCurve c Λ (-|V| ^ (2 * n)) = u := by
    have h1 := VC_uC (c := c) (Λ := Λ) n hn1 hc hΛ.ne hV.le
    have hb0 := uCurve_nonpos c Λ (-|V| ^ (2 * n))
    have : coordV n (vCurve c Λ (uCurve c Λ (-|V| ^ (2 * n)))) = coordV n (vCurve c Λ u) := by
      rw [h1, hdeg]
    exact le_antisymm ((hsm.le_iff_le hb0 hu1.le).1 this.le) ((hsm.le_iff_le hu1.le hb0).1 this.ge)
  refine ⟨?_, hbu⟩
  rw [regionIIRect_eq hn1 hΛ.ne hp, hbu]
  ext q
  constructor
  · rintro ⟨a, b, c', d⟩
    have hq1 : q.1 = u := le_antisymm b a
    have hq2 : q.2 = V := by
      have : coordV n (vCurve c Λ q.1) = V := by rw [hq1, hdeg]
      exact le_antisymm d (this ▸ c')
    exact Prod.ext hq1 hq2
  · intro hq
    have hq' : q = (u, V) := hq
    subst hq'
    exact ⟨le_rfl, le_rfl, hdeg.le, le_rfl⟩

/-- Graph node P:energy-estimates-ii-proposition#energy-identity-dV-and-integration
(`main-2026-12-04.tex` L.1496, L.1510-1512): for `p = (u,V) ∈ ℛ^II` and `D = ℛ^II_{u,V}`
(`regionIIRect`), `κ = κ_{Λ,n}`, a `C²` function `ψ` solving `wave eq for psi II` on `D` satisfies
(i) the pointwise multiplier identity at every point of `D` and (ii) the iterated integrated form
over `ℛ^II_{u,V}` (`V'` from `V_𝒞(u)` to `V`, `u'` from `u` to `u_𝒞(V')`), with the boundary term
`(∂_Vψ)²(u_𝒞(V'),V')` on `𝒞`. Includes the degenerate point on `𝒞`. -/
theorem regionII_energyIdentityDV {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn) :
    let D := regionIIRect n c Λ uIn u V
    let κ := kappaLN n c Λ
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
    ∀ ψ Err : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ D →
      (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
          (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
            partialU D ψ q =
        2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) →
      (∀ q ∈ D,
        -partialU D (fun p => partialV D ψ p ^ 2) q + |q.1|⁻¹ * partialV D ψ q ^ 2 -
            κ * |q.1| ^ (c ^ 2 + 1) * partialU D ψ q * partialV D ψ q -
            2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * partialU D ψ q *
              partialV D ψ q =
          -2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q * partialV D ψ q) ∧
      (∫ V' in VC u..V, (partialV D ψ (u, V') ^ 2 - partialV D ψ (uC V', V') ^ 2)) =
        ∫ V' in VC u..V, ∫ u' in u..uC V',
          (-|u'|⁻¹ * partialV D ψ (u', V') ^ 2 +
            κ * |u'| ^ (c ^ 2 + 1) * partialU D ψ (u', V') * partialV D ψ (u', V') +
            2 * (n : ℝ) * |u'|⁻¹ * |V'| ^ (2 * (n : ℝ) - 1) *
              partialU D ψ (u', V') * partialV D ψ (u', V') -
            2 * (n : ℝ) * |V'| ^ (2 * (n : ℝ) - 1) * Err (u', V') * partialV D ψ (u', V')) := by
  intro D κ uC VC ψ Err hψ heq
  by_cases hnd : VC u < V
  · obtain ⟨hD, -, -, hseg, -⟩ := regionIIRect_geometry hn hcn hΛ hp hnd
    have h := Energy2.energyIdentityDVAndIntegration n c κ ψ Err hD hψ heq
    exact ⟨h.1, h.2 u V uC VC hseg⟩
  · have hle := ((regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.2.1
    have hdeg : VC u = V := le_antisymm hle (not_lt.mp hnd)
    obtain ⟨hDeq, -⟩ := regionIIRect_degenerate hn hcn hΛ hp hdeg
    have hD' : D = {(u, V)} := hDeq
    have hzU : ∀ f q, partialU ({(u, V)} : Set (ℝ × ℝ)) f q = 0 :=
      fun f q => (partial_zero_of_singleton f q).1
    have hzV : ∀ f q, partialV ({(u, V)} : Set (ℝ × ℝ)) f q = 0 :=
      fun f q => (partial_zero_of_singleton f q).2
    rw [hD']
    refine ⟨fun q _ => by simp [hzU, hzV], ?_⟩
    rw [hdeg]
    simp

/-- Graph node P:energy-estimates-ii-proposition#energy-identity-du-and-integration
(`main-2026-12-04.tex` L.1496, L.1520-1522): for `p = (u,V) ∈ ℛ^II`, `D = ℛ^II_{u,V}`,
`κ = κ_{Λ,n}` and a `C²` solution `ψ` of `wave eq for psi II` on `D`: (i) the pointwise
`|u|^{c²}(∂_uψ)²` identity at every point of `D`, and (ii) its iterated integrated form
(`V'` from `V_𝒞(u')` to `V`, `u'` from `u` to `u_𝒞(V)`), with the boundary term on `𝒞`;
the non-negative bulk term it contains is the one the source discards. -/
theorem regionII_energyIdentityDu {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn) :
    let D := regionIIRect n c Λ uIn u V
    let κ := kappaLN n c Λ
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
    ∀ ψ Err : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ D →
      (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
          (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
            partialU D ψ q =
        2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q) →
      (∀ q ∈ D,
        partialV D (fun p => |p.1| ^ (c ^ 2) * partialU D ψ p ^ 2) q +
            (κ * |q.1| ^ (2 * c ^ 2 + 1) +
                2 * (n : ℝ) * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * (n : ℝ) - 1)) *
              partialU D ψ q ^ 2 -
            |q.1| ^ (c ^ 2 - 1) * partialU D ψ q * partialV D ψ q =
          2 * (n : ℝ) * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * (n : ℝ) - 1) * Err q *
            partialU D ψ q) ∧
      (∫ u' in u..uC V, (|u'| ^ (c ^ 2) * partialU D ψ (u', V) ^ 2 -
          |u'| ^ (c ^ 2) * partialU D ψ (u', VC u') ^ 2)) =
        ∫ u' in u..uC V, ∫ V' in VC u'..V,
          (-(κ * |u'| ^ (2 * c ^ 2 + 1) +
              2 * (n : ℝ) * |u'| ^ (c ^ 2 - 1) * |V'| ^ (2 * (n : ℝ) - 1)) *
              partialU D ψ (u', V') ^ 2 +
            |u'| ^ (c ^ 2 - 1) * partialU D ψ (u', V') * partialV D ψ (u', V') +
            2 * (n : ℝ) * |u'| ^ (c ^ 2) * |V'| ^ (2 * (n : ℝ) - 1) * Err (u', V') *
              partialU D ψ (u', V')) := by
  intro D κ uC VC ψ Err hψ heq
  by_cases hnd : VC u < V
  · obtain ⟨hD, hint, hneg, -, hseg⟩ := regionIIRect_geometry hn hcn hΛ hp hnd
    have h := Energy2.energyIdentityDuAndIntegration n c κ ψ Err hD hint hneg hψ heq
    exact ⟨h.1, h.2 u V uC VC hseg⟩
  · have hle := ((regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.2.1
    have hdeg : VC u = V := le_antisymm hle (not_lt.mp hnd)
    obtain ⟨hDeq, huC⟩ := regionIIRect_degenerate hn hcn hΛ hp hdeg
    have hD' : D = {(u, V)} := hDeq
    have huC' : uC V = u := huC
    have hzU : ∀ f q, partialU ({(u, V)} : Set (ℝ × ℝ)) f q = 0 :=
      fun f q => (partial_zero_of_singleton f q).1
    have hzV : ∀ f q, partialV ({(u, V)} : Set (ℝ × ℝ)) f q = 0 :=
      fun f q => (partial_zero_of_singleton f q).2
    rw [hD']
    refine ⟨fun q _ => by simp [hzU, hzV], ?_⟩
    rw [huC']
    simp

end CriticalCollapse.SmallB151
