import C30RTod5TheActualMatchedOriginalClockAndItsOwnEndPhasesPayOneWholeTrueCofinalPhysicalFillingFamilyR2
import C30RSeatSpin.OriginalMarkedHarmonicAndRawFarOrbitsAreCofinalUsingOnlyTheSameStationaryReceipt

namespace EMClassification.Tod4
open Set Function Filter Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.C30RSeatSpinStationaryCofinality
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S]
  [ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem actual_far_reference_generator_keeps_its_own_norm_under_real_time
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(t:ℝ):
    H.g (H.flow.eval t p) (H.T (H.flow.eval t p)) (H.T (H.flow.eval t p))=H.g p (H.T p) (H.T p):=by
  let γ(s:ℝ):M:=H.flow.eval s p
  let q:=H.flow.eval t p
  let δ(s:ℝ):M:=H.flow.eval s q
  have ee:H.flow.eval t∘γ=δ:=by
    funext s
    change H.flow.eval t (H.flow.eval s p)=H.flow.eval s (H.flow.eval t p)
    rw [←H.flow.add,←H.flow.add,add_comm t s]
  have zero:γ 0=p:=H.flow.zero p
  have zero':δ 0=q:=H.flow.zero q
  obtain ⟨sm,gen⟩:=H.complete_generator p
  obtain ⟨_,gen'⟩:=H.complete_generator q
  have cs:MDifferentiableAt RModel STModel γ 0:=sm.contMDiffAt.mdifferentiableAt (by simp)
  have f:ContMDiff STModel STModel ∞ (H.flow.eval t):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hs:=mfderiv_comp_apply (I:=RModel) (I':=STModel) (I'':=STModel) (0:ℝ)
    (f.contMDiffAt.mdifferentiableAt (by simp) : MDifferentiableAt STModel STModel (H.flow.eval t) (γ 0)) cs (1:ℝ)
  rw [ee] at hs
  change velocity δ 0=mfderiv STModel STModel (H.flow.eval t) (γ 0) (velocity γ 0) at hs
  have gv:velocity γ 0=H.T (γ 0):=gen 0
  have dv:velocity δ 0=H.T (δ 0):=gen' 0
  rw [gv,dv,zero,zero'] at hs
  have eq:mfderiv STModel STModel (H.flow.eval t) p (H.T p)=H.T q:=hs.symm
  simpa only [eq] using ((H.metric_stationary t).2 p (H.T p) (H.T p)).symm

/-- The reference for the physical two-page travel is an orbit of
the original selected end. It lies on the literal harmonic radial
rim even if the physical time zero has been changed before filling. -/
theorem c30rTod5_the_same_harmonic_outer_rim_locates_a_real_retained_timelike_origin_before_choosing_the_filling
    {I:Type*}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B floor:ℝ)
    (native:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF B)
    (logRead:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(i₀:I)
    (openFar:(e i₀).source=eAF.source)(readFar:∀q,(e i₀ q).1=(eAF q).1)
    (away:Pairwise (Disjoint on (fun i=>(e i).source))) :
    ∃ b>floor,∀h:I→ℝ,b<h i₀→∀a:ActualEndUnitSphere,
      ∃ u:H.FarLabel,∃ U:H.selectedEnd.ι u.val∈H.outside,
        let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι u.val,U⟩
        let x:=(N.product (0,q)).val
        q=k.symm (Real.exp (h i₀) • a.val) ∧ q∈(e i₀).source ∧ (e i₀ q).1=h i₀ ∧
          q∈c30rTod5SameOriginalCut e h ∧ H.g x (H.T x) (H.T x)<0 :=by
  classical
  obtain ⟨R,RB,RP,RC,target,src,_,_,cut⟩:=native
  obtain ⟨w,hw⟩:=(actual_the_same_marked_harmonic_inverse_and_the_true_raw_far_orbit_agree_cofinally_in_both_directions
    H adm k R RP target cut).1 H.R
  let C:=max (1:ℝ) (max B w)
  have cp:0<C:=zero_lt_one.trans_le (le_max_left _ _)
  let b:=max floor (Real.log C)+1
  refine ⟨b,by unfold b;linarith [le_max_left floor (Real.log C)],?_⟩
  intro h hh a
  let y:=Real.exp (h i₀) • a.val
  have hn:‖y‖=Real.exp (h i₀):=by
    change ‖Real.exp (h i₀) • a.val‖=_
    have aa:‖a.val‖=1:=by
      have h:a.val∈Metric.sphere (0:SpaceModel) 1:=a.property
      simpa only [Metric.mem_sphere,dist_zero_right] using h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),aa,mul_one]
  have L:Real.log C<h i₀:=(le_max_right floor (Real.log C)).trans_lt (by unfold b at hh;linarith)
  have G:C<‖y‖:=by rw [hn,←Real.exp_log cp];exact Real.exp_lt_exp.mpr L
  obtain ⟨yt,u,uf,eq⟩:=hw y ((le_max_right B w).trans (le_max_right (1:ℝ) (max B w)) |>.trans_lt G)
  let o: H.actualOutsideOpen:=(H.actualTailCut u).val
  have v:o.val=H.selectedEnd.ι u.val:=H.actualTailCut_val u
  have U:H.selectedEnd.ι u.val∈H.outside:=v ▸ o.property
  let q:=H.actualOrbitProjection ⟨H.selectedEnd.ι u.val,U⟩
  have rawq:H.actualOrbitProjection o=q:=congrArg H.actualOrbitProjection (Subtype.ext v)
  have qq:q=k.symm y:=rawq.symm.trans eq.symm
  have ky:k q=y:=by rw [qq,k.right_inv yt]
  have qf:q∈eAF.source:=by
    rw [src]
    exact ⟨qq.symm ▸ k.map_target yt,by rw [ky];exact ((le_max_left B w).trans (le_max_right (1:ℝ) (max B w))).trans_lt G⟩
  have qi:q∈(e i₀).source:=by rw [openFar];exact qf
  have qd:(e i₀ q).1=h i₀:=by rw [readFar,logRead q qf,ky,hn,Real.log_exp]
  have kc:q∈c30rTod5SameOriginalCut e h:=by
    intro hh
    obtain ⟨i,hi,dep⟩:=mem_iUnion.mp hh
    by_cases j:i=i₀
    · subst i
      exact (lt_irrefl _ (qd ▸ dep))
    · exact Set.disjoint_left.mp (away j) hi qi
  let s:=(N.product.symm o).1
  have or₂:(N.product.symm o).2=q:=by
    calc
      (N.product.symm o).2=H.actualOrbitProjection (N.product (N.product.symm o)):=(N.orbit _ _).symm
      _=q:=by rw [N.product.apply_symm_apply];exact rawq
  have lift:(N.product (s,q)).val=o.val:=by
    rw [←or₂]
    exact congrArg Subtype.val (N.product.apply_symm_apply o)
  let x:=(N.product (0,q)).val
  have line:H.flow.eval s x=o.val:=by
    change H.flow.eval s (N.product (0,q)).val=o.val
    rw [←N.flow]
    exact lift
  have calm:=actual_far_reference_generator_keeps_its_own_norm_under_real_time H x s
  rw [line,v] at calm
  exact ⟨u,U,qq,qi,qd,kc,calm ▸ (H.future_tail u.val u.property).1⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_harmonic_outer_rim_locates_a_real_retained_timelike_origin_before_choosing_the_filling
