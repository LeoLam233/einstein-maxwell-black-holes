import integration_tod3.RestActualNativeProductJacobiOverlap

/-! In a true adapted chart the physical lapse supplied by normal
normalization must equal the canonical metric expression. This
uses the original time covector of that chart and not a graph
choice. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_native_foliation_lapse_is_canonical
    {U : Set SpaceTimeModel} (G : RestActualOriginalMaximalFoliation U)
    (x : SpaceTimeModel) (hx : x∈U) :
    G.lapse x=restMassTrueGraphLapse G.metric x := by
  have time : chartB G.metric x (G.normal x) (eAxis 0)= -G.lapse x := by
    have E := G.lower x hx 0
    change chartB G.metric x (G.normal x) (eAxis 0)=
      (if (0:Ix4)=0 then -G.lapse x else 0) at E
    simpa only [ite_true] using E
  have sp (i : Ix3) : chartB G.metric x (G.normal x) (eAxis i.succ)=0 := by
    have E := G.lower x hx i.succ
    change chartB G.metric x (G.normal x) (eAxis i.succ)=
      (if i.succ=(0:Ix4) then -G.lapse x else 0) at E
    rwa [ite_eq_right (Fin.succ_ne_zero i)] at E
  have E := rest_mass_actual_positive_lapse_is_unique_for_same_unit_normal G.metric x
    (G.connection x hx) (G.neg _ hx)
    (rest_mass_actual_maximal_foliation_any_point_spatial_block_positive G x hx) (G.normal x)
    (G.unit _ hx) sp (time.symm ▸ (neg_lt_zero.mpr (G.lapsePos _ hx)))
  rw [time,neg_neg] at E
  exact E.symm

#print axioms rest_mass_actual_native_foliation_lapse_is_canonical
end
end EMClassification.Tod3.RestHarmonic
