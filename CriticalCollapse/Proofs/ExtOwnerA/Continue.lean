module

public import CriticalCollapse.Proofs.P5a288.Family
public import CriticalCollapse.Proofs.P5a288.Characteristic
public import CriticalCollapse.Proofs.P5a288.PositiveCone
public import CriticalCollapse.Proofs.Boot271.Root
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open P5a288
open Set

/-- Graph node P52G-CONT (P52-GAPS L137–158):
the maximal auxiliary development contains the full exterior rectangle,
with classical regularity, uniqueness and all four half-constant bounds.
Every open predecessor is stated as its complete source conclusion:
N52 gives the four continuous extensions with their prescribed bottom
values; the four improvement nodes give their estimates and the improved
bounds on each bootstrap rectangle. The landed PA theorem supplies BS3,
and the corner values are bounded from the characteristic hypotheses.
Thresholds precede epsilon, background fields and the development. -/
theorem p52gCont_of_inputs
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (C₁ C₂ K₃ K₄ δ₁ δ₂ Uimp Vimp : ℝ)
    (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1)
    (hUimp : 0 < Uimp) (hVimp : 0 < Vimp) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ U ≤ Uimp ∧
      0 < Vstar ∧ Vstar ≤ 1 ∧ Vstar ≤ Vimp ∧
    ∀ uIn ε T S : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      0 < T → T ≤ Vstar → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = b.radius (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
      LocRi191.IsMaximalBackwardDevelopment m →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
    ∀ (_hGTContN52 : ∀ i ≤ k-1,
      (ContinuousOn (exteriorQ1 B m.domain b.radius m.radius w δ₁ i) m.domain ∧
      ContinuousOn (exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i) m.domain ∧
      ContinuousOn (exteriorQ3 m.domain ψ (-ε) w i) m.domain ∧
      ContinuousOn (exteriorQ4 m.domain ψ (-ε) w i) m.domain) ∧
      (∀ u ∈ Icc uIn (-ε),
        exteriorQ1 B m.domain b.radius m.radius w δ₁ i (u,0) =
          |((partialV B)^[i+2] b.radius) (u,0)|/|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i (u,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (u,0)|/|u|^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (u,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (u,0) = 0) ∧
      (exteriorQ1 B m.domain b.radius m.radius w δ₁ i (-ε,0) =
          |((partialV B)^[i+2] b.radius) (-ε,0)|/ε^(((i:ℝ)+1)*w+1+δ₁) ∧
        exteriorQ2 B m.domain b.lapse m.lapse w δ₂ i (-ε,0) =
          |((partialV B)^[i+1] (fun p => Real.log (b.lapse p))) (-ε,0)|/ε^((i:ℝ)*w+δ₂) ∧
        exteriorQ3 m.domain ψ (-ε) w i (-ε,0) = 0 ∧
        exteriorQ4 m.domain ψ (-ε) w i (-ε,0) = 0)),
    ∀ (_hImproveA1 : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
          exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
          exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
        |partialV m.domain m.radius (u,V)-partialV B b.radius (u,0)| ≤ C₁*V*|u|^(2*w+1)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, 1 ≤ i → i ≤ k-1 →
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ C₁*(V*|u|^(((i:ℝ)+1)*w+δ₂+1)+
          ∑ j ∈ Finset.range i, |u|^(((i-j:ℕ):ℝ)*w)*
            |((partialV m.domain)^[j+1] m.radius) (u,V)-((partialV B)^[j+1] b.radius) (u,0)|)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*w+1+δ₁))),
    ∀ (_hImproveA2 : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
          exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
          exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ C₂*(V*ε^(((i:ℝ)+1)*w)+V*|u|^(((i:ℝ)+1)*w))) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ₂))),
    ∀ (_hImproveA3 : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
          exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
          exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ K₃*V^(5/2:ℝ)*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w))),
    ∀ (_hImproveA4 : ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
          exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
          exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ K₄*V^3*|u|^(2*((i:ℝ)+1)*w+2*δ₁)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
          exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w))),
    R ⊆ m.domain ∧ IsDoubleNullSolution k Λ R m.lapse m.radius m.scalar ∧
      ContDiffOn ℝ k m.scalar R ∧
      ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧
      ContDiffOn ℝ (k+1:ℕ) m.radius R ∧
      (∀ m' : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
        R ⊆ m'.domain → ∀ p ∈ R,
          m'.lapse p = m.lapse p ∧ m'.radius p = m.radius p ∧ m'.scalar p = m.scalar p) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  obtain ⟨C,U_PA,hC,hUPA,hUPA1,hpre⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Uc,hUc,hUc1,hcorner⟩ := normalized_corner_smallness
    (C_H := C_H) (hδ₁₂.trans hδ₂) hδ₂
  let U := min Uimp (min U_PA Uc)
  refine ⟨U,min 1 Vimp,lt_min hUimp (lt_min hUPA hUc),
    ((min_le_right _ _).trans (min_le_left _ _)).trans hUPA1,min_le_left _ _,
    lt_min zero_lt_one hVimp,min_le_left _ _,min_le_right _ _,?_⟩
  intro uIn ε T S hε hεin huIn hT hTstar hS b y hy hy0 hy1 m hmax
  dsimp only
  intro gtContN52 improveA1 improveA2 improveA3 improveA4
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let R := Icc uIn (-ε) ×ˢ Icc 0 T
  let w := Elem.b0c n^2+1
  let ψ := Ren227.renormalizedScalarField k B b.scalar m.scalar
  let q := exteriorQuotients k B m.domain b.radius m.radius b.lapse m.lapse ψ (-ε) w δ₁ δ₂
  have hab : uIn < -ε := by linarith
  have huIn0 : uIn < 0 := by linarith
  have hεU : ε ≤ Uc := by
    have hh : ε ≤ |uIn| := by rw [abs_of_neg huIn0]; linarith
    exact hh.trans (huIn.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hT1 : T ≤ 1 := hTstar.trans (min_le_left _ _)
  have hQ : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < b.radius (u,0) := by
    intro u hu
    rw [← (Bt233.development_traces b.solution hS hy0 m).1 u hu |>.1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hren := renormalizedField_of_positiveCone hε hεin hT hS b.solution hr0 hy hy0 hy1 m
  have hjets := Pa236.p52gPa_development_bottomJets hεin hT hS b.solution hr0 hy hy0 hy1 m
  have hbottom : ∀ u ∈ Icc uIn (-ε), ∀ i ≤ k-1,
      |((partialV m.domain)^[i+1] m.radius) (u,0)-((partialV B)^[i+1] b.radius) (u,0)| ≤ 0*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,0)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ 0*|u|^((i:ℝ)*w+δ₂) ∧
          exteriorFluxU m.domain ψ (-ε) i (u,0) ≤ 0^2*|u|^(2*((i:ℝ)+1)*w) ∧
          exteriorEnergyV m.domain ψ (-ε) i (u,0) ≤ 0^2*|u|^(2*((i:ℝ)+1)*w) := by
    intro u hu i hi
    have he := Bt233.bootstrap_energies_zero_of_inputs hab hT
      (fun v hv => m.contains (Or.inr ⟨hv,rfl⟩))
      (fun v hv => m.contains (Or.inl ⟨rfl,hv⟩)) hren.2.1
      (fun v hv j hj => (hren.2.2 v hv).2 j hj) hi hu
      (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩) (Or.inl rfl)
    have hrj := (hjets u hu).1 (i+1) (by omega)
    have hΩj := (hjets u hu).2 i (by omega)
    simpa only [B,ψ,hrj,hΩj,sub_self,abs_zero,zero_mul,zero_pow,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,le_refl,true_and,exteriorFluxU,exteriorEnergyV] using
      And.intro he.1.le he.2.le
  have hqboot (G : Set (ℝ × ℝ)) (_hGD : G ⊆ m.domain) (hGR : G ⊆ R)
      (hbound : ∀ j, ∀ p ∈ G, q j p ≤ 1) :
      ∀ u V : ℝ, (u,V) ∈ G → ∀ i ≤ k-1, |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
          exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
          exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) := by
    intro u V hp i hi
    have hpR := hGR hp
    by_cases hV0 : V = 0
    · subst V
      exact hbottom u hpR.1 i hi
    have hVp : 0 < V := lt_of_le_of_ne hpR.2.1 (Ne.symm hV0)
    have hup : 0 < |u| := abs_pos.mpr (by linarith [hpR.1.2] : u ≠ 0)
    have hh := (normalizedBounds_iff_bootstrap B m.domain b.radius m.radius b.lapse m.lapse ψ
      (-ε) w δ₁ δ₂ 1 u V i hup hVp).mp
      ((exteriorQuotients_le_iff k B m.domain b.radius m.radius b.lapse m.lapse ψ
        (-ε) w δ₁ δ₂ 1 (u,V)).mp (fun j => hbound j (u,V) hp) i (by omega))
    simpa only [one_mul] using hh
  have hlocal (G : Set (ℝ × ℝ)) (hG : Geom.IsBPast R G) (hGR : G ⊆ m.domain ∩ R)
      (hbound : ∀ j, ∀ p ∈ G, q j p ≤ 1) {p : ℝ × ℝ} (hp : p ∈ G) :
      (Icc p.1 (-ε) ×ˢ Icc 0 p.2 ⊆ m.domain) ∧
      (∀ u ∈ Icc p.1 (-ε), ∀ V ∈ Icc 0 p.2, ∀ i ≤ k-1, |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
          |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
          exteriorFluxU m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
          exteriorEnergyV m.domain ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) := by
    have hpR := (hGR hp).2
    have hrectG : Icc p.1 (-ε) ×ˢ Icc 0 p.2 ⊆ G := by
      intro z hz
      exact hG.2 p hp z ⟨⟨hpR.1.1.trans hz.1.1,hz.1.2⟩,
        hz.2.1,hz.2.2.trans hpR.2.2⟩ ⟨hz.1.1,hz.2.2⟩
    refine ⟨fun z hz => (hGR (hrectG hz)).1,?_⟩
    intro u hu V hV i hi
    exact hqboot G (fun z hz => (hGR hz).1) (fun z hz => (hGR hz).2) hbound
      u V (hrectG ⟨hu,hV⟩) i hi
  have hPc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hP : Geom.IsBPast R R := ⟨Subset.rfl,fun _ _ _ hz _ => hz⟩
  have hcont : ∀ j, ContinuousOn (q j) (m.domain ∩ closure (R \ ∅)) := by
    apply exteriorQuotients_continuousOn
    intro i hi
    exact (gtContN52 i (by omega)).1.imp
      (fun h => h.mono inter_subset_left)
      (fun h => h.imp (fun h => h.mono inter_subset_left)
        (fun h => h.imp (fun h => h.mono inter_subset_left) (fun h => h.mono inter_subset_left)))
  have hstart : ∀ j, ∀ p ∈ m.domain ∩ closure (R \ ∅),
      Geom.tauR (-ε) 0 p = 0 ∨ p ∈ (∅ : Set (ℝ × ℝ)) → q j p ≤ 1 := by
    intro j p hp hstart
    have hpR : p ∈ R := by simpa only [sdiff_empty,hPc.isClosed.closure_eq] using hp.2
    have hz : Geom.tauR (-ε) 0 p = 0 := hstart.resolve_right (Set.notMem_empty p)
    have hpu : p.1 = -ε := by unfold Geom.tauR at hz; linarith [hpR.1.2,hpR.2.1]
    have hpV : p.2 = 0 := by unfold Geom.tauR at hz; linarith [hpR.1.2,hpR.2.1]
    have hpEq : p = (-ε,0) := Prod.ext hpu hpV
    rw [hpEq]
    apply le_trans _ (by norm_num : (1/2:ℝ) ≤ 1)
    apply (exteriorQuotients_le_iff k B m.domain b.radius m.radius b.lapse m.lapse ψ
      (-ε) w δ₁ δ₂ (1/2) (-ε,0)).mpr _ j
    intro i hi
    have hh := hcorner ε hε hεU i B m.domain b.radius m.radius b.lapse m.lapse ψ
      (by simpa only [B,w,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,abs_neg,abs_of_pos hε] using
        b.radiusJets (-ε) ⟨hab.le,le_rfl⟩ (i+2) (by omega))
      (by simpa only [B,w,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,abs_neg,abs_of_pos hε] using
        b.logLapseJets (-ε) ⟨hab.le,le_rfl⟩ (i+1) (by omega) (by omega))
    exact ⟨hh.1,hh.2.1,by rw [hh.2.2.1]; norm_num,by rw [hh.2.2.2]; norm_num⟩
  have himprove : ∀ G, IsCompact G → Geom.IsBPast R G →
      (∅ : Set (ℝ × ℝ)) ⊆ G → G ⊆ m.domain ∩ R →
      (∀ j, ∀ p ∈ G ∩ closure (R \ ∅), q j p ≤ 1) →
      ∀ j, ∀ p ∈ G ∩ closure (R \ ∅), q j p ≤ 1/2 := by
    intro G _hGc hG _h0 hGR hbound j p hp
    have hb : ∀ j, ∀ z ∈ G, q j z ≤ 1 := by
      intro j z hz
      exact hbound j z ⟨hz,by simpa only [sdiff_empty,hPc.isClosed.closure_eq] using (hGR hz).2⟩
    have hl := hlocal G hG hGR hb hp.1
    have hpR := (hGR hp.1).2
    by_cases hp0 : p.2 = 0
    · have hup : 0 < |p.1| := abs_pos.mpr (by linarith [hpR.1.2] : p.1 ≠ 0)
      have hpU : |p.1| ≤ Uc := by
        have hh := huIn.trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [abs_of_neg huIn0] at hh
        rw [abs_of_neg (by linarith [hpR.1.2] : p.1 < 0)]
        linarith [hpR.1.1]
      have hpneg : -|p.1| = p.1 := by rw [abs_of_neg (by linarith [hpR.1.2] : p.1 < 0)]; ring
      apply (exteriorQuotients_le_iff k B m.domain b.radius m.radius b.lapse m.lapse ψ
        (-ε) w δ₁ δ₂ (1/2) p).mpr _ j
      intro i hi
      have hh := hcorner |p.1| hup hpU i B m.domain b.radius m.radius b.lapse m.lapse ψ
        (by simpa only [B,w,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,hpneg] using b.radiusJets p.1 hpR.1 (i+2) (by omega))
        (by simpa only [B,w,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,hpneg] using b.logLapseJets p.1 hpR.1 (i+1) (by omega) (by omega))
      have hpEq : p = (-|p.1|,0) := Prod.ext hpneg.symm hp0
      rw [hpEq]
      have he3 : exteriorQ3 m.domain ψ (-ε) w i (-|p.1|,0) = 0 := by simp [exteriorQ3]
      have he4 : exteriorQ4 m.domain ψ (-ε) w i (-|p.1|,0) = 0 := by simp [exteriorQ4]
      exact ⟨hh.1,hh.2.1,by rw [he3]; norm_num,by rw [he4]; norm_num⟩
    have hVp : 0 < p.2 := lt_of_le_of_ne hpR.2.1 (Ne.symm hp0)
    have hup : 0 < |p.1| := abs_pos.mpr (by linarith [hpR.1.2] : p.1 ≠ 0)
    apply (exteriorQuotients_le_iff k B m.domain b.radius m.radius b.lapse m.lapse ψ
      (-ε) w δ₁ δ₂ (1/2) p).mpr _ j
    intro i hi
    apply (normalizedBounds_iff_bootstrap B m.domain b.radius m.radius b.lapse m.lapse ψ
      (-ε) w δ₁ δ₂ (1/2) p.1 p.2 i hup hVp).mpr
    have h1 := (improveA1 p.1 hpR.1 p.2 hpR.2 hl.1 hl.2).2.2 p.1 ⟨le_rfl,hpR.1.2⟩ p.2 ⟨hpR.2.1,le_rfl⟩ i (by omega)
    have h2 := (improveA2 p.1 hpR.1 p.2 hpR.2 hl.1 hl.2).2 p.1 ⟨le_rfl,hpR.1.2⟩ p.2 ⟨hpR.2.1,le_rfl⟩ i (by omega)
    have h3 := (improveA3 p.1 hpR.1 p.2 hpR.2 hl.1 hl.2).2 p.1 ⟨le_rfl,hpR.1.2⟩ p.2 ⟨hpR.2.1,le_rfl⟩ i (by omega)
    have h4 := (improveA4 p.1 hpR.1 p.2 hpR.2 hl.1 hl.2).2 p.1 ⟨le_rfl,hpR.1.2⟩ p.2 ⟨hpR.2.1,le_rfl⟩ i (by omega)
    exact ⟨h1,h2,h3,h4⟩
  have hprelim : ∀ G, IsCompact G → Geom.IsBPast R G →
      (∅ : Set (ℝ × ℝ)) ⊆ G → G ⊆ m.domain ∩ R →
      (∀ j, ∀ p ∈ G ∩ closure (R \ ∅), q j p ≤ 1) →
      ∀ p ∈ G ∩ closure (R \ ∅), ε/4 ≤ m.radius p ∧ m.lapse p ≤ C := by
    intro G _hGc hG _h0 hGR hbound p hp
    have hb : ∀ j, ∀ z ∈ G, q j z ≤ 1 := by
      intro j z hz
      exact hbound j z ⟨hz,by simpa only [sdiff_empty,hPc.isClosed.closure_eq] using (hGR hz).2⟩
    have hl := hlocal G hG hGR hb hp.1
    have hpR := (hGR hp.1).2
    have hpa := hpre uIn ε hε hεin
      (huIn.trans ((min_le_right _ _).trans (min_le_left _ _))) T S hT hT1 hS
      b.lapse b.radius b.scalar b.solution b.radiusValue b.radiusU b.radiusV
      (fun u hu j hj => b.radiusJets u hu j (by omega))
      (by simpa only [add_sub_cancel_right] using b.lapseValue)
      (fun u hu j hj hjk => b.logLapseJets u hu j hj (by omega))
      y hy hy0 hy1 m δ₁ δ₂
      (by have := (Elem.b0Par_two_sub_alpha n hn).2.2; linarith) hδ₁₂ hδ₂
      p.1 hpR.1 p.2 hpR.2 (fun u hu V hV => hl.1 ⟨hu,hV⟩)
      (fun u hu V hV i hi => (hl.2 u hu V hV i hi).1)
      (fun u hu V hV i hi => (hl.2 u hu V hV i hi).2.1)
      p.1 ⟨le_rfl,hpR.1.2⟩ p.2 ⟨hpR.2.1,le_rfl⟩
    have hup : 0 < |p.1| := abs_pos.mpr (by linarith [hpR.1.2] : p.1 ≠ 0)
    have hu1 : |p.1| ≤ 1 := by
      have hh := huIn.trans (((min_le_right _ _).trans (min_le_left _ _)).trans hUPA1)
      rw [abs_of_neg huIn0] at hh
      rw [abs_of_neg (by linarith [hpR.1.2] : p.1 < 0)]
      linarith [hpR.1.1]
    have hεx : ε ≤ |p.1| := by rw [abs_of_neg (by linarith [hpR.1.2] : p.1 < 0)]; linarith [hpR.1.2]
    refine ⟨(div_le_div_of_nonneg_right hεx (by norm_num)).trans hpa.2.2.1,?_⟩
    have hxpow : |p.1|^(w-1) ≤ 1 := Real.rpow_le_one hup.le hu1 (by dsimp only [w]; nlinarith [sq_nonneg (Elem.b0c n)])
    exact hpa.2.2.2.2.2.1.2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hxpow hC.le)
  have hc := Boot271.gtContBoot_typeR (M₀ := 0) (M₁ := C) m hmax hΛ
    (show (0:ℝ) < 1 from zero_lt_one) (by positivity : 0 < ε/4)
    (P₀ := ∅) isCompact_empty ⟨empty_subset _,by simp⟩ hPc hP (empty_subset _) (empty_subset _)
    q hcont (by simp) hstart himprove hprelim
  have hfull : R ⊆ m.domain := hc.1
  have hscalar : ContDiffOn ℝ k m.scalar R := m.solution.2.2.2.2.1.mono hfull
  have hlapse : ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R :=
    (m.solution.2.2.1.log (fun p hp => (m.solution.2.2.2.2.2.1 p hp).ne')).mono hfull
  refine ⟨hfull,Model2.isDoubleNullSolution_mono m.solution hfull hQ,
    hscalar,hlapse,m.solution.2.2.2.1.mono hfull,?_,?_⟩
  · intro m' hm' p hp
    have he := LocRi191.gtContU_rectangle_overlap m' m
    exact ⟨he.1 ⟨hm' hp,hfull hp⟩,he.2.1 ⟨hm' hp,hfull hp⟩,he.2.2 ⟨hm' hp,hfull hp⟩⟩
  · intro u hu V hV i hi
    by_cases hV0 : V = 0
    · subst V
      simpa only [B,ψ,w,zero_mul,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using hbottom u hu i hi
    have hVp : 0 < V := lt_of_le_of_ne hV.1 (Ne.symm hV0)
    have hup : 0 < |u| := abs_pos.mpr (by linarith [hu.2] : u ≠ 0)
    have hh := (exteriorQuotients_le_iff k B m.domain b.radius m.radius b.lapse m.lapse ψ
      (-ε) w δ₁ δ₂ (1/2) (u,V)).mp
      (fun j => hc.2 j (u,V) (by simpa only [R,mem_prod,sdiff_empty,hPc.isClosed.closure_eq] using And.intro hu hV))
      i (by omega)
    exact (normalizedBounds_iff_bootstrap B m.domain b.radius m.radius b.lapse m.lapse ψ
      (-ε) w δ₁ δ₂ (1/2) u V i hup hVp).mp hh

end CriticalCollapse.ExtOwnerA
