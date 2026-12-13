module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralRestriction
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralOutgoing
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralGeometry
public import CriticalCollapse.Proofs.P5a288.Family
public import CriticalCollapse.Proofs.Boot271.Root

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Geom LocRi191 P5a288

/-- Graph node P52P, continuation step:
the maximal backward development fills the rectangle, with all four
half-constant bootstrap bounds, BS3 and N. BS0–BS3, the outgoing
and bottom edges, all restrictions and normalized continuity are derived
internally. This export leaves only the pointwise P1–P5 assembly. -/
theorem generalized_bootstrap_continuation (k : ℕ) (Λ β δ₁ δ₂ C_H C_L : ℝ)
    (hk : 2 ≤ k) (hΛ : Λ < 0) (hβ : 1 ≤ β) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < β) (hCH : 1 ≤ C_H) (hCL : 1 ≤ C_L) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
    ∀ (a b T : ℝ) (Ωd rd φd : ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ U → 0 < T → T ≤ 1 →
    ∀ m : BackwardDevelopment k Λ (kR a b 0 T) (dataR a b 0 T) ∅ (fun _ => 0) Ωd rd φd,
    IsMaximalBackwardDevelopment m →
    let D := m.domain
    let Ω := m.lapse
    let r := m.radius
    let φ := m.scalar
    let c := fun j u => ((partialV D)^[j] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    (∀ u ∈ Icc a b,
      |partialU D φ (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ k+1 → |((partialV D)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*β))) →
    (∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] ψ) (b,V)| ≤ C_L*V^(k+1-j)*|b|^(((k:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b,0)| ≤ C_L*V*|b|^(((i:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (b,V)-((partialV D)^[i+1] r) (b,0)| ≤
        C_L*V*|b|^(((i:ℝ)+2)*β+1)) →
    D=kR a b 0 T ∧ IsDoubleNullSolution k Λ (kR a b 0 T) Ω r φ ∧
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU D ψ b i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV D ψ b i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*β)) ∧
    (∀ p ∈ D, (2*C_H)⁻¹*|b| ≤ r p ∧
      (2*C_H)⁻¹*|b|^(β+1) ≤ partialV D r p ∧ Ω p ≤ 2*C_H) ∧
    (∀ i ≤ k-1,
      ContinuousOn (exteriorQ1 D D r r β δ₁ i) D ∧
      ContinuousOn (exteriorQ2 D D Ω Ω β δ₂ i) D ∧
      ContinuousOn (exteriorQ3 D ψ b β i) D ∧
      ContinuousOn (exteriorQ4 D ψ b β i) D) ∧
    (∀ p ∈ D, ∃ C : ℝ, 0 < C ∧
      ∀ q ∈ Icc p.1 b ×ˢ Icc 0 p.2, |((partialV D)^[k] ψ) q| ≤ C*q.2) := by
  obtain ⟨Ui,hUi,hUi1,himp⟩ := generalized_domain_improvement k Λ β δ₁ δ₂ C_H C_L
    hk hβ hδ₁ hδ₁₂ hδ₂ hCH hCL
  obtain ⟨Uo,hUo,hUo1,hout⟩ := generalized_outgoing_improvement k β δ₁ δ₂ C_L
    (by omega) (by linarith) (by linarith) hδ₂ (by linarith)
  obtain ⟨Uc,hUc,hUc1,hcorner⟩ := normalized_corner_smallness (C_H := C_H)
    (hδ₁₂.trans hδ₂) hδ₂
  obtain ⟨Ug,hUg,hUg1,hgeo⟩ := generalized_bootstrap_threshold β δ₁ δ₂ C_H C_L 1 1 1 1 1
    hδ₁ hδ₁₂ hδ₂ hCH
  let U := min Ui (min Uo (min Uc Ug))
  have hU : 0 < U := lt_min hUi (lt_min hUo (lt_min hUc hUg))
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUi1
  have hUUi : U ≤ Ui := min_le_left _ _
  have hUUo : U ≤ Uo := (min_le_right _ _).trans (min_le_left _ _)
  have hUUc : U ≤ Uc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUUg : U ≤ Ug := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U,hU,hU1,?_⟩
  intro a b T Ωd rd φd hab hb haU hT hT1 m hmax
  dsimp only
  intro hB hL1 hL2 hL3
  let K := kR a b 0 T
  let D := m.domain
  let Ω := m.lapse
  let r := m.radius
  let φ := m.scalar
  let c := fun j u => ((partialV D)^[j] φ) (u,0)
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  let q := exteriorQuotients k D D r r Ω Ω ψ b β δ₁ δ₂
  have hPc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hP : IsBPast K K := ⟨Subset.rfl,fun _ _ _ hz _ => hz⟩
  have hrpos : ∀ p ∈ D, 0 < r p := fun p hp => m.positive p hp (by simp)
  have hbottom (u : ℝ) (hu : u ∈ Icc a b) : (u,0) ∈ D := m.contains (Or.inr ⟨hu,rfl⟩)
  have hreg := domain_remainder_regular hab hT m.relativeOpen m.sub hbottom m.solution hrpos
  have hx (u : ℝ) (hu : u ∈ Icc a b) : 0 < |u| ∧ |u| ≤ U := by
    have hua : |u| ≤ |a| := by rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)]; linarith [hu.1]
    exact ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,hua.trans haU⟩
  have hN := p52pN (β := β) (δ₁ := δ₁) (δ₂ := δ₂) hab hb hT (by linarith : 0 ≤ C_L)
    m.relativeOpen m.past m.contains m.solution hrpos
    (by intro V hV; simpa only [Nat.add_sub_cancel_left,pow_one] using hL1 V hV k (by omega) le_rfl)
  have hEdge := hout b T D r Ω ψ hb ((hx b ⟨hab.le,le_rfl⟩).2.trans hUUo) hT hT1
    (by
      intro i hi
      exact (hreg.1 (i+1) (by omega)).comp (by fun_prop : ContinuousOn (fun v : ℝ => (b,v)) (Icc 0 T))
        (fun v hv => m.contains (Or.inl ⟨rfl,hv⟩)))
    (by
      intro V hV i hi
      have he : k+1-(i+1)=k-i := by omega
      simpa only [he] using hL1 V hV (i+1) (by omega) (by omega))
    hL2 hL3
  have hBottomQ (u : ℝ) (hu : u ∈ Icc a b) : ∀ j, q j (u,0) ≤ 1/2 := by
    apply (exteriorQuotients_le_iff k D D r r Ω Ω ψ b β δ₁ δ₂ (1/2) (u,0)).mpr
    intro i hi
    have hneg : -|u|=u := by rw [abs_of_neg (hu.2.trans_lt hb)]; ring
    have hh := hcorner |u| (hx u hu).1 ((hx u hu).2.trans hUUc) i D D r r Ω Ω ψ
      (by simpa only [hneg,Nat.cast_add,Nat.cast_ofNat] using (hB u hu).2.2.2.2.2.1 (i+2) (by omega) (by omega))
      (by simpa only [hneg,Nat.cast_add,Nat.cast_one] using (hB u hu).2.2.2.2.2.2.2 (i+1) (by omega) (by omega))
    simp only [hneg] at hh
    exact ⟨hh.1,hh.2.1,by rw [show exteriorQ3 D ψ b β i (u,0)=0 from by simp [exteriorQ3]]; norm_num,
      by rw [show exteriorQ4 D ψ b β i (u,0)=0 from by simp [exteriorQ4]]; norm_num⟩
  have hRaw (G : Set (ℝ × ℝ)) (hGK : G ⊆ K)
      (hbound : ∀ j, ∀ p ∈ G, q j p ≤ 1) :
      ∀ p ∈ G, ∀ i ≤ k-1,
        |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)| ≤ p.2*|p.1|^(((i:ℝ)+1)*β+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (Ω p))) p-((partialV D)^[i] (fun p => Real.log (Ω p))) (p.1,0)| ≤ p.2*|p.1|^((i:ℝ)*β+δ₂) ∧
        exteriorFluxU D ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*β) ∧
        exteriorEnergyV D ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*β) := by
    intro p hp i hi
    have hpK := hGK hp
    by_cases hz : p.2=0
    · have hp0 : p=(p.1,0) := Prod.ext rfl hz
      rw [hp0]
      obtain ⟨he1,he2⟩ := hreg.2.2 p.1 hpK.1 i hi
      change exteriorFluxU D ψ b i (p.1,0)=0 at he1
      change exteriorEnergyV D ψ b i (p.1,0)=0 at he2
      simp only [sub_self,abs_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,he1,he2,le_refl,and_self]
    · have hh := (exteriorQuotients_le_iff k D D r r Ω Ω ψ b β δ₁ δ₂ 1 p).mp
        (fun j => hbound j p hp) i (by omega)
      have hh' := (normalizedBounds_iff_bootstrap D D r r Ω Ω ψ b β δ₁ δ₂ 1 p.1 p.2 i
        (hx p.1 hpK.1).1 (lt_of_le_of_ne hpK.2.1 (Ne.symm hz))).mp hh
      simpa only [one_mul] using hh'
  have himprove : ∀ G, IsCompact G → IsBPast K G → (∅ : Set (ℝ × ℝ)) ⊆ G → G ⊆ D ∩ K →
      (∀ j, ∀ p ∈ G ∩ closure (K \ ∅), q j p ≤ 1) →
      ∀ j, ∀ p ∈ G ∩ closure (K \ ∅), q j p ≤ 1/2 := by
    intro G _hGc hG _h0 hGK hbound j p hp
    have hbnd : ∀ j, ∀ z ∈ G, q j z ≤ 1 := by
      intro j z hz
      exact hbound j z ⟨hz,by simpa only [sdiff_empty,hPc.isClosed.closure_eq] using (hGK hz).2⟩
    have hpK := (hGK hp.1).2
    by_cases hz : p.2=0
    · have hp0 : p=(p.1,0) := Prod.ext rfl hz
      rw [hp0]
      exact hBottomQ p.1 hpK.1 j
    have hVp : 0 < p.2 := lt_of_le_of_ne hpK.2.1 (Ne.symm hz)
    apply (exteriorQuotients_le_iff k D D r r Ω Ω ψ b β δ₁ δ₂ (1/2) p).mpr _ j
    intro i hi
    apply (normalizedBounds_iff_bootstrap D D r r Ω Ω ψ b β δ₁ δ₂ (1/2) p.1 p.2 i
      (hx p.1 hpK.1).1 hVp).mpr
    by_cases hu : p.1=b
    · simpa only [hu] using hEdge p.2 hpK.2 i (by omega)
    have hup : p.1 < b := lt_of_le_of_ne hpK.1.2 hu
    have hQG : Icc p.1 b ×ˢ Icc 0 p.2 ⊆ G := by
      intro z hz'
      exact hG.2 p hp.1 z ⟨⟨hpK.1.1.trans hz'.1.1,hz'.1.2⟩,hz'.2.1,hz'.2.2.trans hpK.2.2⟩
        ⟨hz'.1.1,hz'.2.2⟩
    have hh := himp a b T Ω r φ D hab hb (haU.trans hUUi) hT hT1 m.relativeOpen m.past m.contains
      m.solution hrpos hB hL1 hL2 p.1 p.2 hpK.1.1 hup hVp hpK.2.2
      (fun z hz' => (hGK (hQG hz')).1)
      (fun u hu V hV i hi => hRaw G (fun z hz' => (hGK hz').2) hbnd (u,V) (hQG ⟨hu,hV⟩) i hi)
    exact hh p.1 ⟨le_rfl,hpK.1.2⟩ p.2 ⟨hpK.2.1,le_rfl⟩ i (by omega)
  have hGeom (G : Set (ℝ × ℝ)) (hG : IsBPast K G) (hGD : G ⊆ D)
      (hbound : ∀ j, ∀ p ∈ G, q j p ≤ 1) :
      ∀ p ∈ G, (2*C_H)⁻¹*|b| ≤ r p ∧ (2*C_H)⁻¹*|b|^(β+1) ≤ partialV D r p ∧ Ω p ≤ 2*C_H := by
    apply generalized_bootstrap_geometry hab hb hT hβ hCH (haU.trans hUUg) hUg1
      m.relativeOpen m.past hG hGD m.solution
      (fun x hx hxU => ⟨(hgeo x hx hxU).1,(hgeo x hx hxU).2.2.1⟩)
      (fun u hu => ⟨(hB u hu).2.2.1.1,(hB u hu).2.2.2.2.1.1,(hB u hu).2.2.2.2.2.2.1.2⟩)
    · intro p hp
      have hh := hRaw G hG.1 hbound p hp 0 (by omega)
      simpa only [Function.iterate_one,Function.iterate_zero_apply,Nat.cast_zero,zero_add,zero_mul,one_mul] using
        And.intro hh.1 hh.2.1
    · intro p hp
      exact (hG.1 hp).2.2.trans hT1
  have hPrelim : ∀ G, IsCompact G → IsBPast K G → (∅ : Set (ℝ × ℝ)) ⊆ G → G ⊆ D ∩ K →
      (∀ j, ∀ p ∈ G ∩ closure (K \ ∅), q j p ≤ 1) →
      ∀ p ∈ G ∩ closure (K \ ∅), (2*C_H)⁻¹*|b| ≤ r p ∧ Ω p ≤ 2*C_H := by
    intro G _hGc hG _h0 hGK hbound p hp
    have hbnd : ∀ j, ∀ z ∈ G, q j z ≤ 1 := by
      intro j z hz
      exact hbound j z ⟨hz,by simpa only [sdiff_empty,hPc.isClosed.closure_eq] using (hGK hz).2⟩
    have hh := hGeom G hG (fun z hz => (hGK hz).1) hbnd p hp.1
    exact ⟨hh.1,hh.2.2⟩
  have hcont : ∀ j, ContinuousOn (q j) (D ∩ closure (K \ ∅)) := by
    apply exteriorQuotients_continuousOn
    intro i hi
    obtain ⟨h1,h2,h3,h4⟩ := hN.1 i (by omega)
    exact ⟨h1.mono inter_subset_left,h2.mono inter_subset_left,h3.mono inter_subset_left,h4.mono inter_subset_left⟩
  have hstart : ∀ j, ∀ p ∈ D ∩ closure (K \ ∅), tauR b 0 p=0 ∨ p ∈ (∅ : Set (ℝ × ℝ)) → q j p ≤ 1 := by
    intro j p hp hp0
    have hpK : p ∈ K := by simpa only [sdiff_empty,hPc.isClosed.closure_eq] using hp.2
    have hz : tauR b 0 p=0 := hp0.resolve_right (Set.notMem_empty p)
    have hpu : p.1=b := by unfold tauR at hz; linarith [hpK.1.2,hpK.2.1]
    have hpv : p.2=0 := by unfold tauR at hz; linarith [hpK.1.2,hpK.2.1]
    have hp' : p=(b,0) := Prod.ext hpu hpv
    rw [hp']
    exact (hBottomQ b ⟨hab.le,le_rfl⟩ j).trans (by norm_num)
  have hc := Boot271.gtContBoot_typeR (M₀ := 0) (M₁ := 2*C_H) m hmax hΛ
    zero_lt_one (mul_pos (inv_pos.mpr (by linarith : 0 < 2*C_H)) (abs_pos.mpr hb.ne))
    (P₀ := ∅) isCompact_empty ⟨empty_subset _,by simp⟩ hPc hP (empty_subset _) (empty_subset _)
    q hcont (by simp) hstart himprove hPrelim
  have hKD : K ⊆ D := hc.1
  have hfull : D=K := subset_antisymm m.sub hKD
  have hA : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU D ψ b i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV D ψ b i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*β) := by
    intro u hu V hV i hi
    by_cases hz : V=0
    · subst V
      obtain ⟨he1,he2⟩ := hreg.2.2 u hu i hi
      change exteriorFluxU D ψ b i (u,0)=0 at he1
      change exteriorEnergyV D ψ b i (u,0)=0 at he2
      simp only [sub_self,abs_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,he1,he2,le_refl,and_self]
    have hh := (exteriorQuotients_le_iff k D D r r Ω Ω ψ b β δ₁ δ₂ (1/2) (u,V)).mp
      (fun j => hc.2 j (u,V) (by simpa only [sdiff_empty,hPc.isClosed.closure_eq] using (show (u,V) ∈ K from ⟨hu,hV⟩)))
      i (by omega)
    exact (normalizedBounds_iff_bootstrap D D r r Ω Ω ψ b β δ₁ δ₂ (1/2) u V i
      (hx u hu).1 (lt_of_le_of_ne hV.1 (Ne.symm hz))).mp hh
  refine ⟨hfull,?_,hA,?_,hN.1,?_⟩
  · change IsDoubleNullSolution k Λ K Ω r φ
    rw [← hfull]
    exact m.solution
  · intro p hp
    exact hGeom K hP hKD
      (fun j z hz => (hc.2 j z (by simpa only [sdiff_empty,hPc.isClosed.closure_eq] using hz)).trans (by norm_num))
      p (m.sub hp)
  · intro p hp
    obtain ⟨a',T',C,_haa,_hab,_ht,_htT,hC,hpQ,_hQD,_hQN,hbound⟩ := hN.2 p hp
    refine ⟨C,hC,?_⟩
    intro z hz
    exact hbound z ⟨⟨hpQ.1.1.trans hz.1.1,hz.1.2⟩,hz.2.1,hz.2.2.trans hpQ.2.2⟩

end CriticalCollapse.ExtOwnerD
