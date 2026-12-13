module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.NativeBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.IncomingRadius

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData
open scoped Classical
set_option autoImplicit false

/-- The piecewise radius and scalar used in the last native clause form a
solution on the entire incoming polygon and agree with the supplied fields
at every physical point. The margin is chosen on the given cone. -/
theorem firstStrip_nativeCone {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ Cbg : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hV : 0 < V₀) {Ω r f ΩV rV fV : ℝ × ℝ → ℝ}
    (bg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r f ΩV rV fV)
    (hDB : regionI (b0c n) Λ a ∪ CriticalCollapse.regionII (b0c n) Λ a = b0D a) :
    let P := regionIIV n (b0c n) Λ a ∪ regionExt a V₀
    let un := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
    let R := fun p => if p ∈ P then rV p else (r ∘ un) p
    let F := fun p => if p ∈ P then fV p else (f ∘ un) p
    let J := Icc 0 (rV (a,V₀))
    let g := RiiEps.backgroundConeData n a V₀ R F
    ∃ O : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ (b0P n a V₀) O R F ∧
      HasCenterData (b0D a) (phiCenterLog (b0c n)) (paperLapse n O) (R ∘ toUV n) (F ∘ toUV n) ∧
      (∀ p ∈ b0D a, paperLapse n O p = Ω p ∧ R (toUV n p) = r p ∧ F (toUV n p) = f p) ∧
      R (a,V₀) = rV (a,V₀) ∧
      ∃ B > 0, ∃ δ > 0, ContDiffOn ℝ 3 g J ∧
      (∀ i ≤ 3, ∀ ρ ∈ J, |iteratedDerivWithin i g J ρ| ≤ B) ∧
      (∀ i ≤ 3, iteratedDerivWithin i g (Icc 0 (R (a,0))) (R (a,0)) = iteratedDerivWithin i g J (R (a,0)) ∧
        iteratedDerivWithin i g (Icc (R (a,0)) (rV (a,V₀))) (R (a,0)) = iteratedDerivWithin i g J (R (a,0))) ∧
      (∀ v ∈ Icc (a/2) 0, δ ≤ R (toUV n (a,v)) ∧ R (toUV n (a,v)) ≤ rV (a,V₀)-δ) ∧
      (∀ v ∈ Icc (a/2) 0, 0 < partialV (b0P n a V₀) R (toUV n (a,v)) ∧
        |partialV (b0P n a V₀) F (toUV n (a,v))| ≤ B) ∧
      (∀ v ∈ Ico (a/2) 0, g (R (toUV n (a,v))) = F (toUV n (a,v))) := by
  intro P un R F J g
  obtain ⟨dom,sol,_,er,ef,cen,paper,pos⟩ := firstStrip_fullConeBackground hn hΛ ha hV bg hDB
  rw [dom] at sol pos
  let full (x xv : ℝ × ℝ → ℝ) := fun q : ℝ × ℝ => if q.2 < 0 then x (un q) else xv q
  have changeField (x xv : ℝ × ℝ → ℝ) (h : EqOn (full x xv) xv P) :
      EqOn (fun p => if p ∈ P then xv p else (x ∘ un) p) (full x xv) (b0P n a V₀) := by
    intro p hp
    change (if p ∈ P then xv p else (x ∘ un) p) = _
    by_cases hm : p ∈ P
    · rw [if_pos hm]
      exact (h hm).symm
    · have hv : p.2 < 0 := lt_of_not_ge (fun hv => hm (Or.inr ⟨hp.1,hp.2.1,hv,hp.2.2.2⟩))
      simp only [if_neg hm,full,if_pos hv,Function.comp_apply]
  have er' := changeField r rV er
  have ef' := changeField f fV ef
  have hs := GarfProv.solution_congr (Set.eqOn_refl _ _) er' ef' sol
  have hmap (p : ℝ × ℝ) (hp : p ∈ b0D a) : toUV n p ∈ b0P n a V₀ :=
    ⟨hp.1,hp.2.1.trans_lt hp.2.2,(b0Vchart_le_iff (by omega : 1 ≤ n) (hp.2.1.trans_lt hp.2.2) hp.2.2).2 hp.2.1,
      (b0Vchart_neg hp.2.2).le.trans hV.le⟩
  have hC := RiiOwnerA.riiBc_centerData_congr (Set.eqOn_refl _ _)
    (fun p hp => er' (hmap p hp)) (fun p hp => ef' (hmap p hp)) cen
  have positive (p : ℝ × ℝ) (hp : p ∈ b0P n a V₀) : 0 < partialV (b0P n a V₀) R p :=
    (Calc.partialV_congr er' hp).symm ▸ pos p hp
  have htop : R (a,V₀) = rV (a,V₀) := if_pos (Or.inr ⟨le_rfl,ha,hV.le,le_rfl⟩ : (a,V₀) ∈ P)
  have cone := firstStrip_backgroundConeData_of_exteriorSlope (rb := R) (φb := F) hn hΛ ha hV hs hC
    (fun v hv => positive _ ⟨le_rfl,ha,(b0Vchart_neg ha).le.trans hv.1,hv.2⟩)
  have inverse := (firstStrip_backgroundIncomingInverse ha hs
    (fun v hv => positive _ ⟨le_rfl,ha,hv.1,hv.2⟩)).2
  obtain ⟨B,hB,δ,hδ,reg,jets,endpoint,margin,der⟩ := cone
  change ContDiffOn ℝ 3 g (Icc 0 (R (a,V₀))) at reg
  refine ⟨_,hs,hC,fun p hp => ⟨(paper p hp).1,(er' (hmap p hp)).trans (paper p hp).2.1,
    (ef' (hmap p hp)).trans (paper p hp).2.2⟩,htop,B,hB,δ,hδ,?_,?_,?_,?_,der,?_⟩
  · simpa only [J,htop] using reg
  · simpa only [J,htop] using jets
  · simpa only [J,htop] using endpoint
  · simpa only [J,htop,toUV] using margin
  · intro v hv
    exact inverse _ ⟨(b0Vchart_le_iff (by omega : 1 ≤ n) ha hv.2).2 (by linarith only [ha,hv.1]),
      (b0Vchart_neg hv.2).le.trans hV.le⟩

end CriticalCollapse.Cond
