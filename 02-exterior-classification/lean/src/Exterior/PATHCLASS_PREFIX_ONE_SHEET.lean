import DOC_ACTUAL_PATHCLASS_COVER_CHARTS_R2
import DOC_PATHCLASS_PREFIX_LOCAL_CLOCK

open Set Filter
open scoped Topology
namespace EMClassification

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpaceTimeModel X]

/-- On a neighborhood of every parameter, the actual path-prefix formula
reads in one original sheet. The proof uses actual signed subpaths and
the genuine simply connected chart, even at parameter zero or one. -/
theorem actualPathClassPrefix_eventually_oneSheet
    (x0 x z : X) (a : Path.Homotopic.Quotient x0 x) (p : Path x z)
    (t : unitInterval) :
    ∃ U : ActualPathCoverChart X,
      ∃ b : Path.Homotopic.Quotient x0 U.center.val,
        ∀ᶠ s in 𝓝 t,
          (⟨p s,a.trans (Path.Homotopic.Quotient.mk (actualPathPrefix p s))⟩ :
              actualPathClassCover x0) ∈ actualPathClassSheet x0 U.center.val U.site U.classLeg b := by
  obtain ⟨W,hW,htW,_,hsc⟩ :=
    actualCover_localSimplyConnectedChart (p t) univ isOpen_univ (mem_univ _)
  let U : ActualPathCoverChart X := ⟨W,hW,⟨p t,htW⟩,hsc⟩
  let b : Path.Homotopic.Quotient x0 U.center.val :=
    a.trans (Path.Homotopic.Quotient.mk (actualPathPrefix p t))
  let O := p ⁻¹' W
  have hO : IsOpen O := hW.preimage p.continuous
  have hloc := actualUnitIntervalAffineLeg_eventually_mapsTo O hO t htW
  refine ⟨U,b,?_⟩
  filter_upwards [hloc] with s hs
  have hps : p s ∈ W := by
    have hs1 := hs 1
    rwa [(actualUnitIntervalAffineLeg t s).target] at hs1
  let ys : U.site := ⟨p s,hps⟩
  let _ : SimplyConnectedSpace U.site := U.simplyConnected
  have hh := actualPath_homotopic_of_in_simplyConnected U.site
    (a:=U.center) (b:=ys) (actualPathClockLeg p t s) (U.leg ys)
    (fun r => hs r) (U.leg_mem ys)
  have hleg : Path.Homotopic.Quotient.mk (actualPathClockLeg p t s) = U.classLeg ys :=
    Path.Homotopic.Quotient.eq.mpr hh
  have hpref := Path.Homotopic.Quotient.eq.mpr (actualPathPrefix_trans_clockLeg p t s)
  rw [Path.Homotopic.Quotient.mk_trans] at hpref
  refine ⟨ys,?_⟩
  apply congrArg (fun c => (⟨p s,c⟩ : actualPathClassCover x0))
  exact actualPathClass_overlap_translate a _ _ _ (hleg ▸ hpref)

end EMClassification

#print axioms EMClassification.actualPathClassPrefix_eventually_oneSheet
