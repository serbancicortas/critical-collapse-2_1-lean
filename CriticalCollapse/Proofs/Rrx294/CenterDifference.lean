module

public import CriticalCollapse.Proofs.J0c.SecondJet

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set J0c

/-- Graph node RR-63-DC2-J, J2: the scalar
centre jets through order two cancel exactly for the epsilon and background
solutions. The two source centre tubes use their own frozen within-domain
partials. Existence of the actual tubes remains with the graph predecessors. -/
theorem rr63Dc2J_centerDifference2 (C E : RegularCentre) {c eps : ℝ}
    (hEa : E.a = C.a) (hEb : E.b = C.b)
    (hC : ∀ s ∈ Icc C.a C.b, C.trace s = -c * Real.log (-s))
    (hE : ∀ s ∈ Icc C.a C.b, E.trace s = -((1-eps)*c) * Real.log (-s)) :
    ∀ s ∈ Icc C.a C.b,
      E.scalar (s,s) - (1-eps)*C.scalar (s,s) = 0 ∧
      partialU E.D E.scalar (s,s) - (1-eps)*partialU C.D C.scalar (s,s) = 0 ∧
      partialV E.D E.scalar (s,s) - (1-eps)*partialV C.D C.scalar (s,s) = 0 ∧
      partialU E.D (partialV E.D E.scalar) (s,s) -
        (1-eps)*partialU C.D (partialV C.D C.scalar) (s,s) = 0 ∧
      partialV E.D (partialV E.D E.scalar) (s,s) -
        (1-eps)*partialV C.D (partialV C.D C.scalar) (s,s) = 0 ∧
      partialU E.D (partialU E.D E.scalar) (s,s) -
        (1-eps)*partialU C.D (partialU C.D C.scalar) (s,s) = 0 := by
  have htrace : EqOn E.trace (fun s => (1-eps)*C.trace s) (Icc C.a C.b) := by
    intro s hs
    change E.trace s = (1-eps)*C.trace s
    rw [hC s hs, hE s hs]
    ring
  intro s hs
  have hsE : s ∈ Icc E.a E.b := by simpa only [hEa,hEb] using hs
  have hg1 : derivWithin E.trace (Icc C.a C.b) s =
      (1-eps)*derivWithin C.trace (Icc C.a C.b) s := by
    have hh := iteratedDerivWithin_congr (n := 1) htrace hs
    simpa only [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_one] using hh
  have hg2 : derivWithin (derivWithin E.trace (Icc C.a C.b)) (Icc C.a C.b) s =
      (1-eps)*derivWithin (derivWithin C.trace (Icc C.a C.b)) (Icc C.a C.b) s := by
    have hh := iteratedDerivWithin_congr (n := 2) htrace hs
    rw [iteratedDerivWithin_const_mul_field] at hh
    simpa only [show (2 : ℕ) = 1+1 by rfl, iteratedDerivWithin_succ,
      iteratedDerivWithin_one, iteratedDerivWithin_zero] using hh
  have hCJ := rr63Dc2J0 C hs
  have hEJ := rr63Dc2J0 E hsE
  dsimp only at hCJ hEJ
  rw [hEa,hEb] at hEJ
  rcases hCJ with ⟨_,_,_,_,cU,cV,cUV,cVV,cUU⟩
  rcases hEJ with ⟨_,_,_,_,eU,eV,eUV,eVV,eUU⟩
  refine ⟨sub_eq_zero.mpr (htrace hs), ?_, ?_, ?_, ?_, ?_⟩
  · rw [eU,cU,hg1]
    ring
  · rw [eV,cV,hg1]
    ring
  · rw [eUV,cUV,hg2]
    ring
  · rw [eVV,cVV,hg2]
    ring
  · rw [eUU,cUU,hg2]
    ring

end CriticalCollapse.Rrx294
