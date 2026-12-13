module

public import CriticalCollapse.Proofs.RiiEps.SecondOrderExtendedChain
public import CriticalCollapse.Proofs.RiiEps.ThirdScalarStep

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node STRIP2-G, quantitative transport rows (STRIP2-CLOSE
§§4.2–4.5): the corrected closed-strip scalar estimates through G4, the
second and third radius estimates, and both lapse rows follow from the
source geometry and edge data with one uniform coefficient. -/
theorem strip_quantitative_source_chain (n : ℕ) (A B K L : ℝ)
    (hn : 4 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) :
    let n := (n:ℝ)
    let a := (2*n-1)/(2*n)
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C > 0,
      ∀ T Umax W : ℝ, 0 < T → T < Umax → Umax ≤ U0 → 0 < W → W ≤ 1 →
      W^n ≤ K*T^((a+2)/2) →
      ∀ Omega2 r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (strip (-Umax) (-T) (-W)) Omega2 r phi →
      (∀ p ∈ strip (-Umax) (-T) (-W),
        |p.1|/4 ≤ r p ∧ |r p| ≤ B*|p.1| ∧
        |partialV (strip (-Umax) (-T) (-W)) r p| ≤ B*(|p.1|^(a+2)+|p.2|^(2*n-1)) ∧
        |partialU (strip (-Umax) (-T) (-W)) r p| ≤ B ∧ Omega2 p ≤ B*|p.1|^a) →
      (∀ t ∈ Icc 0 W,
        |Real.sqrt (r (-T,-t))*partialV (strip (-Umax) (-T) (-W)) phi (-T,-t)| ≤
          A*(T^(a+3/2)+t^(n-1))) →
      (∀ U ∈ Icc T Umax,
        |Real.sqrt (r (-U,-W))*partialU (strip (-Umax) (-T) (-W)) phi (-U,-W)| ≤
          A*U^(-(1/2) : ℝ)) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (fun p => Real.log (Omega2 p)) (-T,-t)| ≤
          A*(T^(a+1)+t^(n-1-n/(a+2)))) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) (-T,-t)| ≤
          A*(T^(2*a+2)+t^(n-2)*T^(-(1/2) : ℝ))) →
      (∀ t ∈ Icc 0 W,
        let D := strip (-Umax) (-T) (-W)
        |partialV D (partialV D (fun q => Real.log (Omega2 q))) (-T,-t)| ≤
          A*(T^(2*a+2)+t^(n-2-n/(a+2)))) →
      (∀ t ∈ Icc 0 W,
        let D := strip (-Umax) (-T) (-W)
        |partialV D (partialV D (partialV D phi)) (-T,-t)| ≤
          A*(T^(3*a+3)+t^(n-3)*T^(-(1/2):ℝ)+t^(n-2-n/(a+2))*T^(a+1))) →
      ∀ p ∈ strip (-Umax) (-T) (-W),
        |partialV (strip (-Umax) (-T) (-W)) phi p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) ∧
        |partialU (strip (-Umax) (-T) (-W)) phi p| ≤ C*|p.1|^(-(1 : ℝ)) ∧
        |partialV (strip (-Umax) (-T) (-W)) (fun q => Real.log (Omega2 q)) p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1-n/(a+2))) ∧
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) r) p| ≤
          C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(n-1-n/(a+2))+|p.2|^(2*n-2)) ∧
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) p| ≤
          C*(|p.1|^(2*a+2)+|p.2|^(n-2)*|p.1|^(-(1/2) : ℝ)) ∧
        |partialV (strip (-Umax) (-T) (-W))
          (partialV (strip (-Umax) (-T) (-W)) (fun q => Real.log (Omega2 q))) p| ≤
          C*(|p.1|^(2*a+2)+|p.2|^(n-2-n/(a+2))) ∧
        |partialV (strip (-Umax) (-T) (-W))
          (partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) r)) p| ≤
          C*(|p.1|^(3*a+4)+|p.1|^(a+2)*|p.2|^(n-2-n/(a+2))+|p.2|^(2*n-3)) ∧
        (let D := strip (-Umax) (-T) (-W)
         |partialV D (partialV D (partialV D phi)) p| ≤
           C*(|p.1|^(3*a+3)+|p.2|^(n-3)*|p.1|^(-(1/2):ℝ)+|p.2|^(n-2-n/(a+2))*|p.1|^(a+1))) := by
  intro N a
  have hn' : 4 ≤ N := by
    change (4 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have ha : 1/2 ≤ a := by
    dsimp only [a]
    exact (le_div_iff₀ (by linarith : 0 < 2*N)).mpr (by linarith)
  obtain ⟨U0,hU0,hU01,S,hS,hchain⟩ :=
    second_order_source_chain_with_lapse_and_radius a N A B K L ha hn' hA hB hK
  let C0 := 1+A+B+S
  have hC0 : 1 ≤ C0 := by dsimp only [C0]; linarith only [hA,hB,hS]
  have hA' : A ≤ C0 := by dsimp only [C0]; linarith only [hB,hS]
  have hB' : B ≤ C0 := by dsimp only [C0]; linarith only [hA,hS]
  have hS' : S ≤ C0 := by dsimp only [C0]; linarith only [hA,hB]
  obtain ⟨M,hM,hthird⟩ := third_scalar_from_solution N K C0 L hn' hK hC0
  have scale {x y c d : ℝ} (h : |x| ≤ c*y) (hy : 0 ≤ y) (hcd : c ≤ d) :
      |x| ≤ d*y := h.trans (mul_le_mul_of_nonneg_right hcd hy)
  refine ⟨U0,hU0,hU01,S+M,by linarith,?_⟩
  intro T Umax W hT hTU hUU hW hW1 hwidth O r phi hsol hgeom hDT hN hDTL hDTP hDTL2 hDT3
  let D := strip (-Umax) (-T) (-W)
  have hrows := hchain T Umax W hT hTU hUU hW hW1 hwidth O r phi hsol hgeom hDT hN hDTL hDTP hDTL2
  have hs := hthird T Umax W hT hTU (hUU.trans hU01) hW hW1 hwidth O r phi hsol
    (by
      intro p hp
      obtain ⟨hr0,hr1,hrv,hru,hO⟩ := hgeom p hp
      obtain ⟨hpv,hpu,_,hrvv,hpvv,_,hrvvv⟩ := hrows p hp
      exact ⟨hr0,scale hr1 (abs_nonneg _) hB',hO.trans (mul_le_mul_of_nonneg_right hB' (by positivity)),
        hru.trans hB',scale hrv (by positivity) hB',scale hpu (by positivity) hS',scale hpv (by positivity) hS',
        scale hrvv (by positivity) hS',scale hpvv (by positivity) hS',scale hrvvv (by positivity) hS'⟩)
    (fun t ht => scale (hDT3 t ht)
      (by
        have ht0 := ht.1
        positivity) hA')
  intro p hp
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hrows p hp
  have hS'' : S ≤ S+M := le_add_of_nonneg_right hM.le
  have hM' : M ≤ S+M := le_add_of_nonneg_left hS.le
  exact ⟨scale h1 (by positivity) hS'',scale h2 (by positivity) hS'',
    scale h3 (by positivity) hS'',scale h4 (by positivity) hS'',
    scale h5 (by positivity) hS'',scale h6 (by positivity) hS'',
    scale h7 (by positivity) hS'',scale (hs p hp) (by positivity) hM'⟩

end CriticalCollapse.RiiEps
