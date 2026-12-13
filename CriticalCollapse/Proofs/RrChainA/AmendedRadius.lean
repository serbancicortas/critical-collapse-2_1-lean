module

public import CriticalCollapse.Proofs.Rrx294.Positivity
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData

/-- Graph node R63B-5(c), segment geometry (RR-63B-STEPS L182):
the entire outgoing segment from the centre to a closed-region point stays
in the actual epsilon region, including a crossing of the seam. -/
theorem r63b5_outgoingSegment {uIn uEnd c Λ eps : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ regionIEps uIn uEnd c Λ eps) :
    ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ regionIEps uIn uEnd c Λ eps := by
  intro t ht
  exact ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩

/-- Graph node R63B-5(c), calculus step (RR-63B-STEPS L182):
the sharp outgoing derivative interval gives radius bounds on the closed
segment. Only the within-domain first derivative is used. This is an
analytic component, with its derivative estimate still to be instantiated. -/
theorem r63b5_radiusGap_of_dv {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {u v : ℝ} (huv : u ≤ v)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hr : DifferentiableOn ℝ r D) (hcenter : r (u,u) = 0)
    (hdv : ∀ t ∈ Icc u v, (1/3 : ℝ) ≤ partialV D r (u,t) ∧
      partialV D r (u,t) ≤ 3/4) :
    (v-u)/3 ≤ r (u,v) ∧ r (u,v) ≤ 3*(v-u)/4 := by
  rcases eq_or_lt_of_le huv with heq | hlt
  · subst v
    simp [hcenter]
  have htrace (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivWithinAt (fun s => r (u,s)) (partialV D r (u,t)) (Icc u v) t := by
    have hpath : HasDerivWithinAt (fun s : ℝ => (u,s)) ((0:ℝ),1) (Icc u v) t :=
      (hasDerivWithinAt_const t _ u).prodMk (hasDerivWithinAt_id t _)
    exact (hr _ (hseg t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hpath hseg
  obtain ⟨t,ht,hslope⟩ := exists_hasDerivAt_eq_slope (fun s => r (u,s))
    (fun s => partialV D r (u,s)) hlt
    (fun s hs => (htrace s hs).continuousWithinAt)
    (fun s hs => (htrace s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hbounds := hdv t ⟨ht.1.le,ht.2.le⟩
  rw [hcenter,sub_zero] at hslope
  have hlo := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hbounds.1)
  have hhi := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hbounds.2)
  constructor <;> linarith only [hlo,hhi]

/-- Graph node R63B-5(c), amended by (RR-63B-STEPS L182):
closed radius bounds imply multiplicative comparisons everywhere and the
raw quotient bounds only off Gamma. The stronger source ratio is retained;
both radii are explicitly positive under the off-centre guard. -/
theorem r63b5_amendedRatio {u v rE r : ℝ} (huv : u ≤ v)
    (he : (v-u)/3 ≤ rE ∧ rE ≤ 3*(v-u)/4)
    (hb : (v-u)/3 ≤ r ∧ r ≤ 3*(v-u)/4) :
    (v-u)/4 ≤ rE ∧ rE ≤ 3*(v-u)/4 ∧
    r/3 ≤ rE ∧ rE ≤ 3*r ∧
    (u < v → 0 < r ∧ 0 < rE ∧
      (4/9 : ℝ) ≤ rE/r ∧ rE/r ≤ 9/4 ∧
      (1/3 : ℝ) ≤ rE/r ∧ rE/r ≤ 3) := by
  refine ⟨by linarith only [he.1,huv],he.2,?_,?_,?_⟩
  · linarith only [he.1,hb.2,huv]
  · linarith only [he.2,hb.1,huv]
  · intro hlt
    refine ⟨by linarith only [hb.1,hlt],by linarith only [he.1,hlt],?_⟩
    exact Rrx294.r63b5_radiusRatio (sub_pos.mpr hlt) he.1 he.2 hb.1 hb.2

/-- Graph node R63B-5(c), actual-region analytic reduction under:
the epsilon solution's first derivative gives the closed gap bounds; the
background radius bounds give the off-centre quotient. Source existence
and the derivative estimate remain obligations of R63B-3, rather than a
fragment presented as that predecessor's complete conclusion. -/
theorem r63b5_amendedClauseC_of_dv {uIn uEnd c Λ eps : ℝ}
    {rE r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ regionIEps uIn uEnd c Λ eps)
    (hrE : DifferentiableOn ℝ rE (regionIEps uIn uEnd c Λ eps))
    (hcenter : rE (p.1,p.1) = 0)
    (hdv : ∀ q ∈ regionIEps uIn uEnd c Λ eps,
      (1/3 : ℝ) ≤ partialV (regionIEps uIn uEnd c Λ eps) rE q ∧
      partialV (regionIEps uIn uEnd c Λ eps) rE q ≤ 3/4)
    (hbg : (p.2-p.1)/3 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4) :
    (p.2-p.1)/4 ≤ rE p ∧ rE p ≤ 3*(p.2-p.1)/4 ∧
    r p/3 ≤ rE p ∧ rE p ≤ 3*r p ∧
    (p.1 < p.2 → 0 < r p ∧ 0 < rE p ∧
      (4/9 : ℝ) ≤ rE p/r p ∧ rE p/r p ≤ 9/4 ∧
      (1/3 : ℝ) ≤ rE p/r p ∧ rE p/r p ≤ 3) := by
  have hseg := r63b5_outgoingSegment hp
  have hgap := r63b5_radiusGap_of_dv hp.2.2.1 hseg hrE hcenter
    (fun t ht => hdv _ (hseg t ht))
  exact r63b5_amendedRatio hp.2.2.1 hgap hbg

end CriticalCollapse.RrChainA
