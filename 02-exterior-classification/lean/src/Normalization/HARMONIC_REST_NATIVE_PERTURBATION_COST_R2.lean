import TOD2_NORM_ACTUAL_HARMONIC_WEIGHTED_PERTURBATION

/-! The exact same native rest chart perturbation spends 9 second
jets with zero weight loss and 3 first jets with one coefficient
power. In particular the contraction constant is at most 24 e K. -/
namespace EMClassification
open Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def normOriginalHarmonicPerturbation
    (a:SpaceModel→Matrix Ix3 Ix3 ℝ) (b:SpaceModel→Ix3→ℝ)
    (u:SpaceModel→ℝ) (x:SpaceModel) :=
  (∑ q:Ix3×Ix3,a x q.1 q.2*graphDir (endUnitAxis q.1) (graphDir (endUnitAxis q.2) u) x)+
    ∑ i:Ix3,b x i*graphDir (endUnitAxis i) u x

theorem norm_harmonic_weighted_source_add (f g:SpaceModel→ℝ) (p η A B:ℝ)
    (F:NormHarmonicSourcePrice p η A f) (G:NormHarmonicSourcePrice p η B g) :
    NormHarmonicSourcePrice p η (A+B) (fun x=>f x+g x) := by
  constructor
  · intro x
    exact ((abs_add_le _ _).trans (add_le_add (F.1 x) (G.1 x))).trans_eq (by ring)
  · intro x y
    rw [show f x+g x-(f y+g y)=(f x-f y)+(g x-g y) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (F.2 x y) (G.2 x y))).trans_eq (by ring)

theorem norm_actual_harmonic_same_chart_perturbation_cost
    (a:SpaceModel→Matrix Ix3 Ix3 ℝ) (b:SpaceModel→Ix3→ℝ)
    (u:SpaceModel→ℝ) (δ η ε K:ℝ) (δ0:0≤δ) (ε0:0≤ε) (K0:0≤K)
    (A:∀i j:Ix3,NormHarmonicSourcePrice 0 η ε (fun x=>a x i j))
    (B:∀i:Ix3,NormHarmonicSourcePrice 1 η ε (fun x=>b x i))
    (U:∀i:Ix3,NormHarmonicSourcePrice δ η K (graphDir (endUnitAxis i) u))
    (V:∀i j:Ix3,NormHarmonicSourcePrice (1+δ) η K
      (graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u))) :
    NormHarmonicSourcePrice (1+δ) η (24*ε*K) (normOriginalHarmonicPerturbation a b u) := by
  let f (q:Ix3×Ix3) (x:SpaceModel) :=
    a x q.1 q.2*graphDir (endUnitAxis q.1) (graphDir (endUnitAxis q.2) u) x
  let t (i:Ix3) (x:SpaceModel) := b x i*graphDir (endUnitAxis i) u x
  have f0 (q:Ix3×Ix3) : NormHarmonicSourcePrice (1+δ) η (2*ε*K) (f q) := by
    simpa only [zero_add] using norm_harmonic_weight_source_mul _ _ 0 (1+δ) η ε K le_rfl
      (by linarith only [δ0]) ε0 K0 (A q.1 q.2) (V q.1 q.2)
  have t0 (i:Ix3) : NormHarmonicSourcePrice (1+δ) η (2*ε*K) (t i) :=
    norm_harmonic_weight_source_mul _ _ 1 δ η ε K zero_le_one δ0 ε0 K0 (B i) (U i)
  have Fs := norm_harmonic_weight_source_sums f Finset.univ (1+δ) η (fun _=>2*ε*K) (fun q _=>f0 q)
  have Ts := norm_harmonic_weight_source_sums t Finset.univ (1+δ) η (fun _=>2*ε*K) (fun i _=>t0 i)
  have Q := norm_harmonic_weighted_source_add _ _ (1+δ) η _ _ Fs Ts
  have C : (∑ _q:Ix3×Ix3,2*ε*K)+(∑ _i:Ix3,2*ε*K)=24*ε*K := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  rw [C] at Q
  exact Q

end
end EMClassification
#print axioms EMClassification.norm_harmonic_weighted_source_add
#print axioms EMClassification.norm_actual_harmonic_same_chart_perturbation_cost
