module

public import CriticalCollapse.Proofs.EpsChainA.FutureChart
public import CriticalCollapse.Proofs.Eps290.DevelopmentGeometry

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set Filter Topology B0

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(L2330,L2353): a relatively open source future triangle contains an incoming
segment AFTER its initial cone at every nonvertex cone point. -/
theorem futureDomain_incomingSegment {a v : ℝ} {D : Set (ℝ × ℝ)}
    (hav : a < v) (hp : (a,v) ∈ D)
    (hfuture : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}) :
    ∃ b ∈ Ioo a v, ∀ t ∈ Icc a b, (t,v) ∈ D := by
  obtain ⟨U,hU,hD⟩ := hfuture
  have hp' : (a,v) ∈ U ∩ {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0} := hD ▸ hp
  have hN : {t : ℝ | (t,v) ∈ U} ∈ 𝓝 a :=
    ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp'.1)
  obtain ⟨l,h,ha,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  let b := (a+min v h)/2
  have hb : a < b ∧ b < v ∧ b < h := by
    have hmin : a < min v h := lt_min hav ha.2
    have hm1 := min_le_left v h
    have hm2 := min_le_right v h
    dsimp only [b]
    constructor
    · linarith only [hmin]
    · constructor <;> linarith only [hmin,hm1,hm2]
  refine ⟨b,⟨hb.1,hb.2.1⟩,?_⟩
  intro t ht
  rw [hD]
  exact ⟨hsub ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2.2⟩,
    ht.1,ht.2.trans hb.2.1.le,hp'.2.2.2⟩

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(L2330,L2353–2354): relative openness of the actual barred future domain
supplies all closure-interior points on [VC,V0]. A closed rectangle in the
source domain lies to the future of u=a; no past collar is used. -/
theorem barredFutureCone_mem_closureInterior
    {n : ℕ} (hn : 1 ≤ n) {a VC V0 : ℝ}
    (hVC : VC < 0) (hV0 : 0 < V0)
    (hstart : a < GammaCe.inverseOutgoingChart n VC)
    {D : Set (ℝ × ℝ)}
    (hfuture : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ b0P n a V0)
    (hcone : ∀ V ∈ Icc VC V0, (a,V) ∈ D) :
    ∀ V ∈ Icc VC V0, (a,V) ∈ closure (interior D) := by
  let v := b0vOfV n VC
  have hv : v < 0 := b0vOfV_neg hVC
  have hav : a < v := by
    change a < b0vOfV n VC
    simpa only [GammaCe.inverseOutgoingChart_eq_b0vOfV] using hstart
  let b := (a+v)/2
  have hab : a < b := by dsimp only [b]; linarith only [hav]
  have hb : b < v := by dsimp only [b]; linarith only [hav]
  have hb0 : b < 0 := hb.trans hv
  have hbar : b0Vchart n b < VC := by
    have hh := (b0Vchart_lt_iff hn hb0 hv).mpr hb
    simpa only [v,b0Vchart_b0vOfV hn hVC] using hh
  let S := Icc a b ×ˢ Icc VC V0
  have hS : S ⊆ b0P n a V0 := by
    intro p hp
    have ht0 : p.1 < 0 := hp.1.2.trans_lt hb0
    have hh := (b0Vchart_le_iff hn ht0 hb0).mpr hp.1.2
    exact ⟨hp.1.1,ht0,(hh.trans hbar.le).trans hp.2.1,hp.2.2⟩
  have hconv : Convex ℝ S := (convex_Icc a b).prod (convex_Icc VC V0)
  have hint : (interior S).Nonempty := by
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact (nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr (hVC.trans hV0))
  obtain ⟨U,hU,hD⟩ := hfuture
  intro V hV
  have hp : (a,V) ∈ U := by
    have hh := hcone V hV
    rw [hD] at hh
    exact hh.1
  have hcl := GT03.mem_closure_interior_of_convex_inter_open hconv hint hU
    (show (a,V) ∈ U ∩ S from ⟨hp,⟨le_rfl,hab.le⟩,hV⟩)
  apply closure_mono (interior_mono (show U ∩ S ⊆ D from ?_)) hcl
  intro p hp
  rw [hD]
  exact ⟨hp.1,hS hp.2⟩

end CriticalCollapse.EpsChainA
