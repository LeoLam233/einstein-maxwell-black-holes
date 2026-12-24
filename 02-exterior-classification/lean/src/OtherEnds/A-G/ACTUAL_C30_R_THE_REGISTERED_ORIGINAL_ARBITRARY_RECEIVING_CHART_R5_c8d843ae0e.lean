import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import integration_tod3.StationaryActualAffineProductSmooth
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod3.ChartCovariance
/-- The *existing* raw smooth affine product pays all the derivative rows,
including the actual original stationary vector, on any smooth local section.
The spatial chart of the target is arbitrary; it is not replaced by the
source, and its projection derivative is not assumed invertible. -/
theorem ClassificationInput.the_actual_registered_stationary_product_at_its_own_clock_supplies_all_physical_derivatives_of_the_true_one_section_projection_into_its_given_orbit_chart
    (H:ClassificationInput (M:=M) (S:=S)):
    let N:=H.actualOutsideOpen; let Q:=OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∀(t:N→ℝ)(E:N≃ℝ×Q),ContMDiff STModel RModel ∞ t →
        ContMDiff (RModel.prod CutModel) STModel ∞ E.symm →
        (∀v:N,E v=(t v,H.actualOrbitProjection v)) →
        (∀s:ℝ,∀q:Q,(E.symm (s,q)).val=H.flow.eval s (E.symm (0,q)).val) →
      ∀(χ:SpaceModel→N)(x:SpaceModel),ContMDiffAt 𝓘(ℝ,SpaceModel) STModel ∞ χ x→
      ∀(a:OpenPartialHomeomorph Q SpaceModel),let q:=H.actualOrbitProjection (χ x)
        q∈a.source→ContMDiffAt CutModel 𝓘(ℝ,SpaceModel) ∞ a q→ContMDiffAt 𝓘(ℝ,SpaceModel) CutModel ∞ a.symm (a q)→
        ∀m:M,(χ x).val∈(extChartAt STModel m).source →
        let p: M :=(χ x).val;let b:=extChartAt STModel m
        let u:=fun z:SpaceModel=>a (H.actualOrbitProjection (χ z))
        let τ:=t∘χ;let w:ℝ×SpaceModel:=(τ x,u x)
        let V:=fun z:ℝ×SpaceModel=>b (E.symm (z.1,a.symm z.2)).val
        let zχ:=fun z:SpaceModel=>b (χ z).val
        let K:SpaceModel→L[ℝ]SpaceTimeModel:=(fderiv ℝ V w).comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)
        ContDiffAt ℝ ∞ τ x ∧ ContDiffAt ℝ ∞ u x ∧ ContDiffAt ℝ ∞ V w ∧
        V w=b p ∧ (zχ=ᶠ[𝓝 x] fun z=>V (τ z,u z)) ∧
        fderiv ℝ V w (1,0)=chartForward m p (H.T p) ∧
        ∀v:SpaceModel,fderiv ℝ zχ x v=(fderiv ℝ τ x v) • (chartForward m p (H.T p))+K (fderiv ℝ u x v):=by
  classical
  intro N Q
  let _ : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro t E ct es coord flow χ x sm a q qs forwardSmooth vs m mp p b u τ w V zχ K
  let read:=fun z:ℝ×SpaceModel=>E.symm (z.1,a.symm z.2)
  have back(q':Q)(hq:q'∈a.source)(T:ℝ):read (T,a q')=E.symm (T,q'):=by
    change E.symm (T,a.symm (a q'))=_
    rw [a.left_inv hq]
  have readEq (z:SpaceModel)(hq:H.actualOrbitProjection (χ z)∈a.source):read (τ z,u z)=χ z:=by
    rw [show read (τ z,u z)=E.symm (t (χ z),H.actualOrbitProjection (χ z)) from back _ hq _,←coord,E.symm_apply_apply]
  have atC:read w=χ x:=readEq x qs
  have vv:V w=b p:=congrArg (fun s:N=>b s.val) atC
  have st:ContDiffAt ℝ ∞ τ x:=contMDiffAt_iff_contDiffAt.mp (ct.contMDiffAt.comp x sm)
  have proj:ContMDiffAt 𝓘(ℝ,SpaceModel) CutModel ∞ (fun z=>H.actualOrbitProjection (χ z)) x:=
    H.actualOrbitProjection_smooth.contMDiffAt.comp x sm
  have su:ContDiffAt ℝ ∞ u x:=contMDiffAt_iff_contDiffAt.mp (forwardSmooth.comp x proj)
  have eq:zχ=ᶠ[𝓝 x] fun z=>V (τ z,u z):=by
    filter_upwards [proj.continuousAt.tendsto.eventually (a.open_source.eventually_mem qs)] with z hz
    exact congrArg (fun s:N=>b s.val) (readEq z hz).symm
  let c:=actualAxisRepack
  let R:=fun z:SpaceTimeModel=>E.symm ((c z).1,a.symm (c z).2)
  let rest:=fun z:SpaceTimeModel=>b (R z).val
  let ζ:=c.symm w
  have sz:c ζ=w:=c.apply_symm_apply w
  have rp:R ζ=χ x:=by change read (c ζ)=χ x;rw [sz,atC]
  have clockC:ContMDiff STModel RModel ∞ (fun z:SpaceTimeModel=>(c z).1):=
    contMDiff_iff_contDiff.mpr (contDiff_fst.comp c.contDiff)
  have angC:ContMDiff STModel 𝓘(ℝ,SpaceModel) ∞ (fun z:SpaceTimeModel=>(c z).2):=
    contMDiff_iff_contDiff.mpr (contDiff_snd.comp c.contDiff)
  have invS:ContMDiffAt 𝓘(ℝ,SpaceModel) CutModel ∞ a.symm (c ζ).2:=by rw [sz];exact vs
  have rc:ContMDiffAt STModel STModel ∞ R ζ:= es.contMDiffAt.comp ζ (clockC.contMDiffAt.prodMk (invS.comp ζ angC.contMDiffAt))
  have ps:(R ζ).val∈b.source:=by rw [rp];exact mp
  have bs:ContMDiffAt STModel STModel ∞ b (R ζ).val:=contMDiffAt_extChartAt' (by simpa only [b,extChartAt_source] using ps)
  have cm:ContMDiff STModel STModel ∞ (fun n:N=>n.val):=contMDiff_subtype_val
  have rr:ContDiffAt ℝ ∞ rest ζ:=contMDiffAt_iff_contDiffAt.mp (bs.comp ζ (cm.contMDiffAt.comp ζ rc))
  have global:V=rest∘c.symm:=by
    funext v
    change b (read v).val=b (read (c (c.symm v))).val
    rw [c.apply_symm_apply]
  have sv:ContDiffAt ℝ ∞ V w:=by
    rw [global]
    exact rr.comp w c.symm.contDiff.contDiffAt
  let ev:ℝ×SpaceModel→L[ℝ]SpaceTimeModel:=fderiv ℝ V w
  let i0:=ContinuousLinearMap.inl ℝ ℝ SpaceModel
  let i1:=ContinuousLinearMap.inr ℝ ℝ SpaceModel
  let γ:=fun r:ℝ=>(r,u x)
  have g0:HasFDerivAt γ i0 (τ x):=(hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  let B:= (E.symm (0,q)).val
  let o:=fun r:ℝ=>H.flow.eval r B
  have orbit(r:ℝ):read (r,u x)=E.symm (r,q):=back q qs r
  have cp:o (τ x)=p:=by
    have eF:E.symm (τ x,q)=χ x:=(orbit (τ x)).symm.trans atC
    exact (flow (τ x) q).symm.trans (congrArg (fun n:N=>n.val) eF)
  have wro:V∘γ=b∘o:=by
    funext r
    change b (read (r,u x)).val=b (o r)
    rw [orbit];exact congrArg b (flow r q)
  have os:MDifferentiableAt RModel STModel o (τ x):=(H.complete_generator B).1.contMDiffAt.mdifferentiableAt (by simp)
  have br:ContMDiffAt STModel STModel ∞ b (o (τ x)):=by
    rw [cp]
    exact contMDiffAt_extChartAt' (by simpa only [b,extChartAt_source] using mp)
  have time:fderiv ℝ V w (1,0)=chartForward m p (H.T p):=by
    have jet: fderiv ℝ (V∘γ) (τ x)=ev.comp i0:=
      ((sv.differentiableAt (by simp)).hasFDerivAt.comp (τ x) g0).fderiv
    have man:=mfderiv_comp (τ x) (br.mdifferentiableAt (by simp)) os
    rw [mfderiv_eq_fderiv] at man
    have readT:mfderiv RModel STModel o (τ x) (1:ℝ)=H.T (o (τ x)):=(H.complete_generator B).2 (τ x)
    calc
      _=fderiv ℝ (V∘γ) (τ x) 1:=congrArg (fun A:ℝ→L[ℝ]SpaceTimeModel=>A 1) jet.symm
      _=fderiv ℝ (b∘o) (τ x) 1:=congrArg (fun A:ℝ→SpaceTimeModel=>fderiv ℝ A (τ x) 1) wro
      _=chartForward m (o (τ x)) (H.T (o (τ x))):=by
        rw [man]
        change chartForward m (o (τ x)) (mfderiv RModel STModel o (τ x) (1:ℝ))=_
        rw [readT]
      _=_:=congrArg (fun a:M=>chartForward m a (H.T a)) cp
  refine ⟨st,su,sv,vv,eq,time,?_⟩
  intro v
  have pair:=((st.differentiableAt (by simp)).hasFDerivAt.prodMk (su.differentiableAt (by simp)).hasFDerivAt)
  have deriv:HasFDerivAt zχ (ev.comp ((fderiv ℝ τ x).prod (fderiv ℝ u x))) x:=
    by
      have dv:HasFDerivAt V ev (τ x,u x):=(sv.differentiableAt (by simp)).hasFDerivAt
      have dc:HasFDerivAt (V∘(fun k:SpaceModel=>(τ k,u k))) (ev.comp ((fderiv ℝ τ x).prod (fderiv ℝ u x))) x:=dv.comp x pair
      exact dc.congr_of_eventuallyEq eq
  have parts:(fderiv ℝ τ x v,fderiv ℝ u x v)=(fderiv ℝ τ x v) • ((1,0):ℝ×SpaceModel)+(0,fderiv ℝ u x v):=by
    apply Prod.ext
    · change fderiv ℝ τ x v=(fderiv ℝ τ x v) • (1:ℝ)+(0:ℝ)
      simp [smul_eq_mul]
    · change _=_ • (0:SpaceModel)+_;rw [smul_zero,zero_add]
  rw [deriv.fderiv]
  change ev (fderiv ℝ τ x v,fderiv ℝ u x v)=_
  have et:ev (1,0)=chartForward m p (H.T p):=time
  change ev (_,_)=_ + ev (0,fderiv ℝ u x v)
  rw [parts,map_add,map_smul,et]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_registered_stationary_product_at_its_own_clock_supplies_all_physical_derivatives_of_the_true_one_section_projection_into_its_given_orbit_chart
