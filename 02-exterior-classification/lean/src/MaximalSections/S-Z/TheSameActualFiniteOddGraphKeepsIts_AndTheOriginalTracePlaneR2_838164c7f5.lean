import C30RTod5TheSameActualReflectedFiniteGraphHasIntegrablePhysicalWeakFluxAndSourceOnEveryOneOfItsGenuineSignedRoomsR4

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The actual negative sheet inherits the same positive-sheet
slope and pressure prices, not separate data for a new graph.
At a point on the plane only the actual trace jet is used. -/
theorem c30rTod5_the_actual_positive_finite_half_and_its_true_trace_jet_give_the_same_two_prices_everywhere_on_its_signed_odd_graph
    (G:Cov2)(O:Set SpaceModel)(Oinv:MapsTo actualGraphFaceReflect O O)
    (b:SpaceModel→ℝ)(b₀:∀x,x 0=0→b x=0)
    (bd:∀x∈O,0<x 0→DifferentiableAt ℝ b x)
    (Jinv:actualGraphFaceMetricPull G=G)
    (mu M:ℝ)
    (det:∀x∈O,IsUnit (G (actualGraphFaceJetSpacetime (actualGraphOddJet b x))).det)
    (pos:∀x∈O,0<x 0→
      ‖(actualGraphFullJetDisplay b x).2.2‖≤M ∧
      mu≤actualGraphFaceJetPressure G (actualGraphFullJetDisplay b x))
    (face:∀x∈O,x 0=0→
      ‖(actualGraphFullJetDisplay (actualGraphOddExtension b) x).2.2‖≤M ∧
      mu≤actualGraphFaceJetPressure G (actualGraphFullJetDisplay (actualGraphOddExtension b) x)):
    ∀x∈O,‖(actualGraphFullJetDisplay (actualGraphOddExtension b) x).2.2‖≤M ∧
      mu≤actualGraphFaceJetPressure G (actualGraphFullJetDisplay (actualGraphOddExtension b) x):=by
  have read(x:SpaceModel):actualGraphOddJet b x=actualGraphFullJetDisplay (actualGraphOddExtension b) x:=
    c30rTod5_the_literal_odd_written_jet_is_the_actual_full_first_jet_of_its_own_reflected_height b x
  have same(x:SpaceModel)(hp:0<x 0):actualGraphOddJet b x=actualGraphFullJetDisplay b x:=
    c30rTod5_the_true_positive_half_old_graph_has_the_same_first_jet_after_odd_placement b x hp
  intro x hx
  rcases lt_trichotomy (x 0) 0 with hn|hn|hn
  · let R:=actualGraphFaceReflect
    have nR:0<(R x) 0:=by rw [actualGraphFaceReflect_normal];exact neg_pos.mpr hn
    have Rx:R x∈O:=Oinv hx
    have inv:=c30rTod5_the_actual_odd_first_jet_reads_both_true_open_halves_without_a_global_half_graph_derivative
      b b₀ x hn.ne (fun y h hp=>bd y (h.elim (fun k=>k.symm ▸ hx) (fun k=>k.symm ▸ Rx)) hp)
    have norm:‖(actualGraphFaceJetReflect (actualGraphOddJet b x)).2.2‖=‖(actualGraphOddJet b x).2.2‖:=by
      change ‖-R (actualGraphOddJet b x).2.2‖=_
      rw [norm_neg]
      exact R.norm_map _
    have rx:=pos (R x) Rx nR
    have je:actualGraphFullJetDisplay b (R x)=actualGraphFaceJetReflect (actualGraphOddJet b x):=
      (same (R x) nR).symm.trans inv
    have pay:‖(actualGraphFaceJetReflect (actualGraphOddJet b x)).2.2‖≤M ∧
        mu≤actualGraphFaceJetPressure G (actualGraphFaceJetReflect (actualGraphOddJet b x)):=je ▸ rx
    have press:=c30rTod5_the_actual_vertical_graph_four_flux_and_pressure_obey_the_original_opposite_normal_metric_symmetry
      G (actualGraphOddJet b x) (congrFun Jinv _) (det x hx)
    have p:actualGraphFaceJetPressure G (actualGraphFaceJetReflect (actualGraphOddJet b x))=
        actualGraphFaceJetPressure G (actualGraphOddJet b x):=press.1
    have out:‖(actualGraphOddJet b x).2.2‖≤M ∧
        mu≤actualGraphFaceJetPressure G (actualGraphOddJet b x):=⟨norm ▸ pay.1,p ▸ pay.2⟩
    exact (read x) ▸ out
  · exact face x hx hn
  · exact ((same x hn).symm.trans (read x)) ▸ pos x hx hn

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_finite_half_and_its_true_trace_jet_give_the_same_two_prices_everywhere_on_its_signed_odd_graph
