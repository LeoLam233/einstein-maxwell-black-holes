import C30RSeatEndsEveryDeepPointOfTheOriginalPositiveGravityCountedTimeZeroMapAndItsEntireActualOrbitCarryTheUniformInverseClockPriceOfTheSameCanonicalFamily
import C30RTod5TheSameOriginalNormalizedOrbitClockReadsItsRealInverseSquareInEveryTrueFourDimensionalEndWriterR4

namespace EMClassification.Tod4
open Set Function Filter Topology C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "E" => SpaceTimeModel
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- The real normalized clock on an original non-extreme end has the
uniform negative pole of its own signed material room, with its
unchanged original angular labels. Only the old stationary product
and its exact time are read, not any lapse of a selected graph. -/
theorem c30rTod5_the_same_actual_counted_material_end_and_its_literal_clock_germ_pay_the_uniform_original_inverse_on_every_deep_normalized_orbit
    {C:Type*}[TopologicalSpace C]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(low a:ℝ)
    (target:e.target=Ioi low×ˢ(univ:Set C))
    (T Sclock:M→ℝ)(Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (read:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (write:ℝ→C→M)
    (eq:∀s>a,∀y,(N.product (0,e.symm (s,y))).val=write s y)
    (matchClock:∀s>a,∀y,T=ᶠ[𝓝 (N.product (0,e.symm (s,y))).val] Sclock)
    (price:OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe Sclock write):
    ∀u:ℝ,∃l:ℝ,∀s≥l,∀y:C,
      e.symm (s,y)∈e.source ∧ (e (e.symm (s,y))).1=s ∧
      c30rTod5OriginalTrueOrbitInverseClock N (e.symm (s,y))≤ -u:=by
  intro u
  obtain ⟨d,m,dp,mp,raw⟩:=price
  let b:=|u|+1
  have bp:0<b:=add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let δ:=min d (min 1 (m/b))
  have δp:0<δ:=lt_min dp (lt_min zero_lt_one (div_pos mp bp))
  let l:=max (max low a) (-Real.log δ)+1
  refine ⟨l,?_⟩
  intro s sl y
  have sa:a<s:=by
    have h:a≤max (max low a) (-Real.log δ):=(le_max_right _ _).trans (le_max_left _ _)
    dsimp only [l] at sl
    linarith only [h,sl]
  have sb₀:low<s:=by
    have h:low≤max (max low a) (-Real.log δ):=(le_max_left _ _).trans (le_max_left _ _)
    dsimp only [l] at sl
    linarith only [h,sl]
  have et:(s,y)∈e.target:=by rw [target];exact ⟨sb₀,mem_univ _⟩
  refine ⟨e.map_target et,congrArg Prod.fst (e.right_inv et),?_⟩
  let r:=Real.exp (-s)
  have rp:0<r:=Real.exp_pos _
  have nr:-Real.log r=s:=by simp [r]
  have rδ:r<δ:=by
    have bnd: -Real.log δ≤max (max low a) (-Real.log δ):=le_max_right _ _
    dsimp only [l] at sl
    exact (Real.exp_lt_exp.mpr (by linarith only [bnd,sl] : -s < Real.log δ)).trans_eq (Real.exp_log δp)
  have rd:r<d:=rδ.trans_le (min_le_left _ _)
  obtain ⟨X,z,Xevent,values⟩:=raw r ⟨rp,rd⟩ y
  have pe:X z=(N.product (0,e.symm (s,y))).val:=
    (Xevent.trans (congrArg (fun h=>write h y) nr)).trans (eq s sa y).symm
  have flow0:H.flow.eval 0∘X=X:=funext (fun z=>H.flow.zero (X z))
  let G:=restMassActualNativeSpacetimeTensorPull X H.g z
  have rho:G.det<0 ∧ c30rTod5ActualClockDualSquare G (fun i=>chartPartial (Sclock∘X) z i)≤ -m/r^2:=by
    have h:=(values 0).2 1 (by norm_num)
    simpa only [flow0,c30rSharpIdentityAtOriginalParameter,G] using h
  have Tloc:ContMDiffAt STModel RModel ∞ T (X z):=by
    rw [pe]
    exact Ts.contMDiffAt (H.actualOutside_isOpen.mem_nhds (N.product (0,e.symm (s,y))).property)
  have Tlinear(t:ℝ)(q:Q):T (N.product (t,q)).val=t:=
    (congrArg Prod.fst (read (N.product (t,q)))).symm.trans (congrArg Prod.fst (N.product.symm_apply_apply (t,q)))
  have ident:=c30rTod5_the_original_matched_clock_inverse_is_the_full_dual_square_of_that_same_clock_in_each_actual_end_writer
    N Qe T Tlinear (e.symm (s,y)) 0 X z pe Tloc (isUnit_iff_ne_zero.mpr rho.1.ne)
  have sclock:T=ᶠ[𝓝 (X z)]Sclock:=pe.symm ▸ matchClock s sa y
  have germ := sclock.comp_tendsto ident.1.continuousAt
  have der:(fun i=>chartPartial (T∘X) z i)=(fun i=>chartPartial (Sclock∘X) z i):=by
    funext i
    change fderiv ℝ (T∘X) z (eAxis i)=fderiv ℝ (Sclock∘X) z (eAxis i)
    rw [germ.fderiv_eq]
  have inspect:c30rTod5OriginalTrueOrbitInverseClock N (e.symm (s,y))≤ -m/r^2:=by
    rw [ident.2,der]
    exact rho.2
  have rone:r≤1:=rδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have rb:r≤m/b:=rδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have rm:r^2≤m/b:=(by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr rone)] : r^2≤r).trans rb
  have sb:b≤m/r^2:=(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by
    have hh: r^2*b≤m:=(le_div_iff₀ bp).mp rm
    simpa only [mul_comm] using hh)
  have ub:u≤b:=by dsimp only [b];linarith only [le_abs_self u]
  exact inspect.trans (by simpa only [neg_div] using neg_le_neg (ub.trans sb))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_counted_material_end_and_its_literal_clock_germ_pay_the_uniform_original_inverse_on_every_deep_normalized_orbit
