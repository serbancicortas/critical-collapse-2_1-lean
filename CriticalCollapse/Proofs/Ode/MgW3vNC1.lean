module

public import Mathlib
public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

/-!
# Graph node `MG-W3V#N-C1` ( L1061–L1070)

MG-W3V Step 1: on a compact `K ⊆ D` avoiding the centre, `N := ∂_u∂_vφ` equals
`-(∂_u r · Q + ∂_v r · P)/(2r)` (wave φ), is `C¹(K)`, and `∂_v N = a Z + S` with
`a := -∂_u r/(2r) ∈ C²(K)` and `S ∈ C¹(K)` given by the explicit formula of L1066–L1068.
Partials are the frozen within-`D` partials `partialU D`, `partialV D`; `C^k(K)` is
`ContDiffOn ℝ k · K`.
-/

namespace CriticalCollapse
namespace Ode

open Set Filter Topology

/-- Points of a development off the centre are in the closure of the interior of `D`. -/
lemma mem_closure_interior_of_development {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpc : p ∉ centerLine) : p ∈ closure (interior D) := by
  obtain ⟨_, hDsub, ⟨U, hU, hDU⟩, _⟩ := hdev
  have hpdom := hDsub hp
  have hpU : p ∈ U := by rw [hDU] at hp; exact hp.1
  have hlt : p.1 < p.2 := lt_of_le_of_ne hpdom.2.1 hpc
  -- the curve `t ↦ (p.1 + t, p.2 - t)` enters `interior D` for small `t > 0`
  set γ : ℝ → ℝ × ℝ := fun t => (p.1 + t, p.2 - t) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = p := by simp [hγ]
  have hT : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
    rw [← hγ0]; exact hγc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hT
  have hUev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ U :=
    (hT.eventually (hU.mem_nhds hpU))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (p.2 - p.1) / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hUev, hsmall, hpos] with t htU hts ht0
  have hopen : IsOpen (U ∩ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 2 * rIn}) := by
    apply hU.inter
    have h1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
    have h3 : IsOpen {q : ℝ × ℝ | q.2 < 2 * rIn} := isOpen_lt continuous_snd continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : U ∩ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 2 * rIn} ⊆ D := by
    intro q hq
    rw [hDU]
    exact ⟨hq.1, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
  apply interior_maximal hsub hopen
  refine ⟨htU, ?_, ?_, ?_⟩
  · simp only [hγ]; linarith [hpdom.1]
  · simp only [hγ]; linarith
  · simp only [hγ]; linarith [hpdom.2.2]

/-- `N = -(∂_u r · Q + ∂_v r · P)/(2r)` with `P = ∂_uφ`, `Q = ∂_vφ` ((wave φ) off `Γ`). -/
noncomputable def mgW3vN (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) / (2 * r p)

/-- `a := -∂_u r/(2r)`. -/
noncomputable def mgW3vA (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -partialU D r p / (2 * r p)

/-- `S := -(∂_v∂_u r · Q + ∂_v²r · P + ∂_v r · N)/(2r) + (∂_u r · Q + ∂_v r · P) ∂_v r/(2r²)`
. -/
noncomputable def mgW3vS (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialV D (partialU D r) p * partialV D φ p + partialV D (partialV D r) p * partialU D φ p +
      partialV D r p * mgW3vN D r φ p) / (2 * r p) +
    (partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) * partialV D r p /
      (2 * r p ^ 2)

/-- Graph node MG-W3V#N-C1 ( L1061–L1070, MG-W3V Step 1): let `(D, Ω², r, φ)` be a
`C^k` development (`k ≥ 2`; in particular a `𝒞²` development) and `K ⊆ D` with `K ∩ Γ = ∅`
(the node's `K` is such a set). Then on `K`: `N := ∂_u∂_vφ` equals
`-(∂_u r · Q + ∂_v r · P)/(2r)`; this function is `C¹(K)`; `a := -∂_u r/(2r)` is `C²(K)`;
`S` (explicit formula `mgW3vS`) is `C¹(K)`; and `∂_v N = a Z + S` with `Z = ∂_v²φ`. -/
theorem mgW3v_NC1 {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) {K : Set (ℝ × ℝ)} (hK : K ⊆ D)
    (hKΓ : ∀ p ∈ K, p ∉ centerLine) :
    (∀ p ∈ K, partialU D (partialV D φ) p = mgW3vN D r φ p) ∧
    ContDiffOn ℝ 1 (mgW3vN D r φ) K ∧
    ContDiffOn ℝ 2 (mgW3vA D r) K ∧
    ContDiffOn ℝ 1 (mgW3vS D r φ) K ∧
    ∀ p ∈ K, partialV D (partialU D (partialV D φ)) p =
      mgW3vA D r p * partialV D (partialV D φ) p + mgW3vS D r φ p := by
  obtain ⟨hk, hD, -, hr, hφ, -, heq⟩ := hdev.2.2.2.2.2.1
  have hrz := hdev.2.2.2.2.2.2.1
  set D' : Set (ℝ × ℝ) := D \ centerLine with hD'
  have hKD' : K ⊆ D' := fun p hp => ⟨hK hp, hKΓ p hp⟩
  have hD'r : ∀ p ∈ D', r p ≠ 0 := fun p hp h => hp.2 ((hrz p hp.1).2.mp h)
  have hD'r2 : ∀ p ∈ D', 2 * r p ≠ 0 := fun p hp => mul_ne_zero two_ne_zero (hD'r p hp)
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by exact_mod_cast hk)
  have hr3 : ContDiffOn ℝ 3 r D := hr.of_le (by exact_mod_cast (by omega : 3 ≤ k + 1))
  have hP : ContDiffOn ℝ 1 (partialU D φ) D :=
    DoubleNull.contDiffOn_partialU (n := 1) (hφ2.of_le (by norm_num)) hD
  have hQ : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (hφ2.of_le (by norm_num)) hD
  have hur : ContDiffOn ℝ 2 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU (n := 2) (hr3.of_le (by norm_num)) hD
  have hvr : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 2) (hr3.of_le (by norm_num)) hD
  have hvur : ContDiffOn ℝ 1 (partialV D (partialU D r)) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (hur.of_le (by norm_num)) hD
  have hvvr : ContDiffOn ℝ 1 (partialV D (partialV D r)) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (hvr.of_le (by norm_num)) hD
  have hnum : ContDiffOn ℝ 1
      (fun q => partialU D r q * partialV D φ q + partialV D r q * partialU D φ q) D :=
    ((hur.of_le (by norm_num)).mul hQ).add ((hvr.of_le (by norm_num)).mul hP)
  have h2r : ContDiffOn ℝ 3 (fun q => 2 * r q) D := contDiffOn_const.mul hr3
  have hN : ContDiffOn ℝ 1 (mgW3vN D r φ) D' :=
    (hnum.neg.mono sdiff_subset).div ((h2r.of_le (by norm_num)).mono sdiff_subset) hD'r2
  -- (wave φ) off Γ
  have hwave : ∀ p ∈ D', partialU D (partialV D φ) p = mgW3vN D r φ p := by
    intro p hp
    have h := (heq p hp.1).1
    have h2 := hD'r2 p hp
    unfold mgW3vN
    rw [eq_div_iff h2]
    linear_combination h
  refine ⟨fun p hp => hwave p (hKD' hp), hN.mono hKD', ?_, ?_, ?_⟩
  · exact ((hur.neg.mono sdiff_subset).div ((h2r.of_le (by norm_num)).mono sdiff_subset)
      hD'r2).mono hKD'
  · have h1 : ContDiffOn ℝ 1 (fun q => -(partialV D (partialU D r) q * partialV D φ q +
        partialV D (partialV D r) q * partialU D φ q + partialV D r q * mgW3vN D r φ q)) D' :=
      (((hvur.mul hQ).add (hvvr.mul hP)).mono sdiff_subset |>.add
        (((hvr.of_le (by norm_num)).mono sdiff_subset).mul hN)).neg
    have h2 : ContDiffOn ℝ 1 (fun q => (partialU D r q * partialV D φ q +
        partialV D r q * partialU D φ q) * partialV D r q) D' :=
      (hnum.mul (hvr.of_le (by norm_num))).mono sdiff_subset
    have h3 : ContDiffOn ℝ 1 (fun q => 2 * r q ^ 2) D' :=
      (contDiffOn_const.mul ((hr3.of_le (by norm_num)).pow 2)).mono sdiff_subset
    have h3n : ∀ q ∈ D', 2 * r q ^ 2 ≠ 0 := fun q hq =>
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hD'r q hq))
    exact ((h1.div ((h2r.of_le (by norm_num)).mono sdiff_subset) hD'r2).add
      (h2.div h3 h3n)).mono hKD'
  · intro p hpK
    have hp' := hKD' hpK
    have hp := hp'.1
    have hud : UniqueDiffWithinAt ℝ D p := hD p hp
    have hpi := mem_closure_interior_of_development hdev hp hp'.2
    -- D' is a neighbourhood of p within D
    have hD'nhds : D' ∈ 𝓝[D] p := by
      have hcl : IsClosed centerLine := isClosed_eq continuous_fst continuous_snd
      rw [mem_nhdsWithin]
      exact ⟨centerLineᶜ, hcl.isOpen_compl, hp'.2, fun q hq => ⟨hq.2, hq.1⟩⟩
    have hev : partialU D (partialV D φ) =ᶠ[𝓝[D] p] mgW3vN D r φ :=
      Filter.mem_of_superset hD'nhds (fun q hq => hwave q hq)
    have step1 : partialV D (partialU D (partialV D φ)) p = partialV D (mgW3vN D r φ) p := by
      simp only [partialV]
      rw [hev.fderivWithin_eq (hwave p hp')]
    -- differentiability within D at p
    have dur : DifferentiableWithinAt ℝ (partialU D r) D p :=
      DoubleNull.differentiableWithinAt_partialU (hr3.of_le (by norm_num)) hD hp
    have dvr : DifferentiableWithinAt ℝ (partialV D r) D p :=
      DoubleNull.differentiableWithinAt_partialV (hr3.of_le (by norm_num)) hD hp
    have dQ : DifferentiableWithinAt ℝ (partialV D φ) D p :=
      DoubleNull.differentiableWithinAt_partialV hφ2 hD hp
    have dP : DifferentiableWithinAt ℝ (partialU D φ) D p :=
      DoubleNull.differentiableWithinAt_partialU hφ2 hD hp
    have dr : DifferentiableWithinAt ℝ r D p :=
      DoubleNull.differentiableWithinAt_of_contDiffOn hr3 (by norm_num) hp
    have h2rp := hD'r2 p hp'
    have hinvd := (hasFDerivAt_inv h2rp).comp_hasFDerivWithinAt p
      (dr.hasFDerivWithinAt.const_mul 2)
    have hinvV : partialV D (fun q => (2 * r q)⁻¹) p =
        -((2 * r p) ^ 2)⁻¹ * (2 * partialV D r p) := by
      have e := DoubleNull.partialV_eq_of_hasFDerivWithinAt hinvd hud
      refine e.trans ?_
      simp [partialV]
      ring
    have hNform : mgW3vN D r φ = fun q =>
        (-(partialU D r q * partialV D φ q + partialV D r q * partialU D φ q)) * (2 * r q)⁻¹ := by
      funext q; simp [mgW3vN, div_eq_mul_inv]
    have dnum : DifferentiableWithinAt ℝ
        (fun q => -(partialU D r q * partialV D φ q + partialV D r q * partialU D φ q)) D p :=
      ((dur.mul dQ).add (dvr.mul dP)).neg
    have dinv : DifferentiableWithinAt ℝ (fun q => (2 * r q)⁻¹) D p :=
      hinvd.differentiableWithinAt
    have hnumV : partialV D
        (fun q => -(partialU D r q * partialV D φ q + partialV D r q * partialU D φ q)) p =
        -(partialV D (partialU D r) p * partialV D φ p + partialU D r p * partialV D (partialV D φ) p
          + (partialV D (partialV D r) p * partialU D φ p +
            partialV D r p * partialV D (partialU D φ) p)) := by
      have e1 : partialV D
          (fun q => -(partialU D r q * partialV D φ q + partialV D r q * partialU D φ q)) p =
          -partialV D
          (fun q => (partialU D r q * partialV D φ q + partialV D r q * partialU D φ q)) p := by
        simp only [partialV, fderivWithin_fun_neg hud, neg_apply]
      rw [e1, DoubleNull.partialV_add (f := fun q => partialU D r q * partialV D φ q)
          (g := fun q => partialV D r q * partialU D φ q) hud (dur.mul dQ) (dvr.mul dP),
        DoubleNull.partialV_mul hud dur dQ, DoubleNull.partialV_mul hud dvr dP]
    have hschw : partialV D (partialU D φ) p = mgW3vN D r φ p := by
      rw [← DoubleNull.partialU_partialV_comm hφ2 hD hp hpi, hwave p hp']
    rw [step1, hNform, DoubleNull.partialV_mul hud dnum dinv, hnumV, hinvV, hschw]
    unfold mgW3vA mgW3vS
    field_simp
    ring

end Ode
end CriticalCollapse
