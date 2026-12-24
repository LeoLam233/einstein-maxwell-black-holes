import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_TANGENCY_FOLLOWS_SAME_ORBIT

/-! The vanishing lapse from the actual tilted graph is exactly
tangency of the original Killing vector. The argument divides
only by the pairing with the *regular timelike vertical*, never
by the possibly zero Killing lapse. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section

abbrev ActualTiltedPhysicalPair :=
  (ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ

theorem actualGraph_same_tilted_normal_pair_reads_defining_derivative
    (g : ActualTiltedPhysicalPair) (n V : ℝ×SpaceModel) (d : SpaceModel→L[ℝ]ℝ)
    (orth : ∀ z,g n (d z,z)=0) :
    g n V=(V.1-d V.2)*g n (1,0) := by
  have P : V=(V.1-d V.2) • ((1,0):ℝ×SpaceModel)+(d V.2,V.2) := by
    apply Prod.ext
    · change V.1=(V.1-d V.2)*1+d V.2
      ring
    · simp
  calc
    _ = g n ((V.1-d V.2) • ((1,0):ℝ×SpaceModel)+(d V.2,V.2)) := congrArg (g n) P
    _ = _ := by rw [map_add,map_smul,orth,add_zero,smul_eq_mul]

theorem actualGraph_same_tilted_zero_lapse_is_original_T_tangency
    (g : ActualTiltedPhysicalPair) (n V : ℝ×SpaceModel)
    (u : SpaceModel→ℝ) (x : SpaceModel)
    (vertical : g n (1,0)≠0)
    (orth : ∀ z,g n (fderiv ℝ u x z,z)=0)
    (Z : -g n V=0) :
    V.1=fderiv ℝ u x V.2 := by
  have E := actualGraph_same_tilted_normal_pair_reads_defining_derivative g n V (fderiv ℝ u x) orth
  have p : (V.1-fderiv ℝ u x V.2)*g n (1,0)=0 := E.symm.trans (neg_eq_zero.mp Z)
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right vertical)

theorem actualGraph_same_tilted_lapse_zero_neighborhood_contains_original_orbit
    (u : SpaceModel→ℝ) (p : ℝ→ℝ×SpaceModel) (T : ℝ×SpaceModel→ℝ×SpaceModel)
    (g : SpaceModel→ActualTiltedPhysicalPair) (n : SpaceModel→ℝ×SpaceModel)
    (O : Set SpaceModel) (t₀ t₁ B C e : ℝ)
    (e₀ : 0<e) (B₀ : 0≤B) (C₀ : 0≤C) (short : ((1+B)*C)*e<1)
    (initial : (p 0).1=u (p 0).2)
    (HU : ∀ y∈O,DifferentiableAt ℝ u y)
    (N : ∀ y∈O,‖fderiv ℝ u y‖≤B)
    (box : ∀ s∈Icc (-e) e,(p s).2∈O ∧ (p s).1∈Icc t₀ t₁ ∧ u (p s).2∈Icc t₀ t₁)
    (dp : ∀ s∈Icc (-e) e,HasDerivAt p (T (p s)) s)
    (vertical : ∀ y∈O,g y (n y) (1,0)≠0)
    (orth : ∀ y∈O,∀ z,g y (n y) (fderiv ℝ u y z,z)=0)
    (zero : ∀ y∈O,-g y (n y) (T (u y,y))=0)
    (V : ∀ y∈O,∀ r∈Icc t₀ t₁,∀ s∈Icc t₀ t₁,
      ‖T (r,y)-T (s,y)‖≤C*|r-s|) :
    ∀ s∈Icc (-e) e,(p s).1=u (p s).2 :=
  actualGraph_short_actual_stationary_orbit_stays_on_same_tangent_height u p T O t₀ t₁ B C e e₀ B₀ C₀
    short initial HU N box dp
    (fun y Y=>actualGraph_same_tilted_zero_lapse_is_original_T_tangency
      (g y) (n y) (T (u y,y)) u y (vertical y Y) (orth y Y) (zero y Y)) V

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_tilted_normal_pair_reads_defining_derivative
#print axioms EMClassification.Tod4.actualGraph_same_tilted_zero_lapse_is_original_T_tangency
#print axioms EMClassification.Tod4.actualGraph_same_tilted_lapse_zero_neighborhood_contains_original_orbit
