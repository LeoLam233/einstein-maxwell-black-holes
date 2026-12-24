import C30RSeatEndsRindlerFourCore
import C30RSeatEndsRindlerTrace
import C30RSeatEndsCornerOpen
import C30RSeatEndsCornerGamma
import C30RSeatEndsCornerClockExact
open Set Filter Function Topology Matrix
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
set_option backward.isDefEq.respectTransparency false

/-- One fixed four-dimensional coordinate room. The matrix entries are
calculated by differentiating the *original* two-foot exponential into
H.g. On its entire lip part the angular block is positive definite;
scalar equality here holds for every pair of four real input vectors. -/
def MaterialFourRindlerAtlas {H:ClassificationInput (M:=M) (S:=S)} {l:ActualS1OriginalLabel H}
    (A:H.ActualDoubleAxisMark l) : Prop :=
  let p:=l.point;let e:=extChartAt STModel p;let Y:=OriginalCornerTransversePlane A.room.axis
  let E:=ℝ×ℝ×Y;let Q:=A.room.actualAngularLipImmersion
  let k:=fun b:Bool=>fun y:Y=>fderiv ℝ (e∘(A.foot b).flow) (y,0) ((0,1):Y×ℝ)
  let B:=fun z:E=>Q z.2.2
  let v:=fun z:E=>chartBackward p (B z) (z.1 • ((1:ℝ) • k true z.2.2)+z.2.1 • ((1:ℝ) • k false z.2.2))
  let F:=fun z:E=>H.actualExpBase (B z,v z)
  ∃V:(ℝ×ℝ)≃L[ℝ]Y,
    let m:=materialFourCartesian V
    let f:=e∘F∘materialRindlerToNull Y∘m
    let g:=fun a u w:MaterialFourSpace=>chartB (coordTensor H.g p) (f a) (fderiv ℝ f a u) (fderiv ℝ f a w)
    let G:MaterialFourSpace→Matrix (Fin 4) (Fin 4) ℝ:=fun a i j=>g a (Pi.single i 1) (Pi.single j 1)
    ∃(U:OpenPartialHomeomorph MaterialFourSpace SpaceTimeModel)(O:Set MaterialFourSpace),
      IsOpen O ∧ (0:MaterialFourSpace)∈O ∧ O⊆U.source ∧ (∀x,U x=f x) ∧
      (∀z∈O,ContDiffAt ℝ ∞ f z ∧ F (materialRindlerToNull Y (m z))∈e.source) ∧
      (∀i j:Fin 4,ContDiffOn ℝ ∞ (fun z=>G z i j) O) ∧
      ∀z∈O,z 0=0→z 1=0→ ∃C>0,
        (∀u w:MaterialFourSpace,g z u w=C*(-(u 0*w 0)+u 1*w 1)+
          A.room.actualAngularLipMetric (V (z 2,z 3)) (V (u 2,u 3)) (V (w 2,w 3))) ∧
        ∀u:ℝ×ℝ,u≠0→0<A.room.actualAngularLipMetric (V (z 2,z 3)) (V u) (V u)

theorem one_registered_physical_corner_owns_its_smooth_Fin_four_Rindler_matrix_in_one_open_ambient_room
    {H:ClassificationInput (M:=M) (S:=S)} {l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l) :
    MaterialFourRindlerAtlas A := by
  classical
  unfold MaterialFourRindlerAtlas
  intro p e Y E Q k B v F
  let V:(ℝ×ℝ)≃L[ℝ]Y:=ContinuousLinearEquiv.ofFinrankEq (by
    rw [show Module.finrank ℝ Y=2 from original_corner_true_transverse_plane_finrank A.room.axis A.room.unit_axis,Module.finrank_prod,Module.finrank_self])
  refine ⟨V,?_⟩
  intro m f g G
  let T:=materialRindlerToNull Y
  let f₀:=e∘F∘T
  let Lip:=fun z:MaterialFourSpace=>V (z 2,z 3)
  have read:=registered_original_corner_bi_exponential_has_exact_positive_Rindler_lip_metric_and_native_inverse A
  have smooth:=registered_original_corner_unit_material_exponential_is_smooth_in_a_fixed_open_four_dimensional_room A
  have pos:=in_each_true_material_corner_the_written_angular_block_is_the_positive_original_lip_metric A
  obtain ⟨U₀,C₀,own,chart,_,_,_,_,_,_⟩:=read.self_of_nhds
  let P:MaterialFourSpace≃L[ℝ]E:=(LinearEquiv.ofBijective m.toLinearMap (materialFourCartesian_bijective V)).toContinuousLinearEquiv
  let U:=P.toHomeomorph.toOpenPartialHomeomorph.trans U₀
  have u0:(0:MaterialFourSpace)∈U.source:=by
    refine ⟨by trivial,?_⟩
    change m (0:MaterialFourSpace)∈U₀.source
    rw [map_zero];exact own
  have cval(x:MaterialFourSpace):U x=f x:=chart (m x)
  have spread:Tendsto (T.comp m) (𝓝 (0:MaterialFourSpace)) (𝓝 (0:E)) := by
    exact Eq.mp (congrArg (fun w:E=>Tendsto (T.comp m) (𝓝 0) (𝓝 w)) (T.comp m).map_zero) ((T.comp m).continuous.tendsto 0)
  have s0:∀ᶠ z:MaterialFourSpace in 𝓝 0,F (T (m z))∈e.source ∧ ContDiffAt ℝ ∞ f z:=by
    have at0:∀ᶠ x:E in 𝓝 (0:E),F x∈e.source ∧ ContDiffAt ℝ ∞ (e∘F) x:=smooth.self_of_nhds
    filter_upwards [spread.eventually at0] with z sz
    exact ⟨sz.1,sz.2.comp z (T.comp m).contDiff.contDiffAt⟩
  have lc:Continuous Lip:=V.continuous.comp ((continuous_apply 2).prodMk (continuous_apply 3))
  have lift:Tendsto Lip (𝓝 (0:MaterialFourSpace)) (𝓝 (0:Y)):=by
    have h:Lip 0=0:=V.map_zero
    exact Eq.mp (congrArg (fun x:Y=>Tendsto Lip (𝓝 0) (𝓝 x)) h) (lc.tendsto 0)
  let Good:=U.source∩{z:MaterialFourSpace|F (T (m z))∈e.source ∧ ContDiffAt ℝ ∞ f z} ∩
    {z:MaterialFourSpace| let y:=Lip z
      (∀u w:Y,chartB (coordTensor H.g p) ((e∘Q) y) (fderiv ℝ (e∘Q) y u) (fderiv ℝ (e∘Q) y w)=A.room.actualAngularLipMetric y u w) ∧
      (∀u:Y,u≠0→0<chartB (coordTensor H.g p) ((e∘Q) y) (fderiv ℝ (e∘Q) y u) (fderiv ℝ (e∘Q) y u)) ∧
      ∃c>0,∀u w:E,chartB (coordTensor H.g p) (f₀ (0,0,y)) (fderiv ℝ f₀ (0,0,y) u) (fderiv ℝ f₀ (0,0,y) w)=c*(-(u.1*w.1)+u.2.1*w.2.1)+
        chartB (coordTensor H.g p) ((e∘Q) y) (fderiv ℝ (e∘Q) y u.2.2) (fderiv ℝ (e∘Q) y w.2.2) ∧
        ContDiffAt ℝ ∞ f₀ (0,0,y)}
  have gn:Good∈𝓝 (0:MaterialFourSpace):=by
    filter_upwards [U.open_source.mem_nhds u0,s0,lift.eventually pos,lift.eventually read] with z zu zs zz zr
    obtain ⟨_,c,_,_,_,_,cp,fs,block,_⟩:=zr
    exact ⟨⟨zu,zs⟩,zz.1,zz.2,c,cp,fun u w=>⟨block u w,fs⟩⟩
  let O:=interior Good
  have oz:(0:MaterialFourSpace)∈O:=mem_interior_iff_mem_nhds.mpr gn
  have sub:O⊆Good:=interior_subset
  refine ⟨U,O,isOpen_interior,oz,fun z h=>(sub h).1.1,cval,fun z h=>⟨(sub h).1.2.2,(sub h).1.2.1⟩,?_,?_⟩
  · intro i j z hz
    have zs:ContDiffAt ℝ ∞ f z:=(sub hz).1.2.2
    have target:f z∈e.target:=e.map_source (sub hz).1.2.1
    have sc:ContDiffAt ℝ ∞ (chartB (coordTensor H.g p)∘f) z:=((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds target)).comp z zs
    have col(i:Fin 4):ContDiffAt ℝ ∞ (fun x=>fderiv ℝ f x (Pi.single i 1)) z:=(zs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact ((sc.clm_apply (col i)).clm_apply (col j)).contDiffWithinAt
  · intro z hz z0 z1
    obtain ⟨same,pd,c,cp,block⟩:=(sub hz).2
    have lip:m z=(0,0,Lip z):=by change (z 0,z 1,Lip z)=_;rw [z0,z1]
    have reg:ContDiffAt ℝ ∞ f₀ (m z):=lip.symm ▸ (block 0 0).2
    have field(u:MaterialFourSpace):fderiv ℝ f z u=fderiv ℝ f₀ (0,0,Lip z) (m u):=by
      have h:=((reg.differentiableAt (by simp)).hasFDerivAt.comp z m.hasFDerivAt).fderiv
      change fderiv ℝ (f₀∘m) z _=_
      rw [h,lip];rfl
    refine ⟨c,cp,?_,?_⟩
    · intro u w
      change chartB (coordTensor H.g p) (f₀ (m z)) (fderiv ℝ f z u) (fderiv ℝ f z w)=_
      rw [lip,field,field,(block (m u) (m w)).1,same]
      rfl
    · intro u nu
      have vnu:V u≠0:=fun h=>nu (V.injective (h.trans V.map_zero.symm))
      exact lt_of_lt_of_eq (pd (V u) vnu) (same (V u) (V u))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_registered_physical_corner_owns_its_smooth_Fin_four_Rindler_matrix_in_one_open_ambient_room
