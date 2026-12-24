import integration_tod3.SpinActualNativeCompactMetricExtension
import integration_tod3.PairedFluxActualCutoffPhysicalStokes

/-! Each actual compact collar contribution uses its own genuine chart
germ. The raw h and sources need only be smooth on that chart; an
extension is used to apply Euclidean Stokes and then cancels exactly. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_switched_same_chart_germ
    (h g : SpatialCov2) (A B C D : SpaceModel→ℝ)
    (E J V W : SpaceModel→Tangent) (x : SpaceModel)
    (H : g=ᶠ[𝓝 x] h) (a : C=ᶠ[𝓝 x] A) (b : D=ᶠ[𝓝 x] B)
    (e : V=ᶠ[𝓝 x] E) (j : W=ᶠ[𝓝 x] J) :
    actualNativeSwitchIntrinsicDensity g C D V W x=
      actualNativeSwitchIntrinsicDensity h A B E J x := by
  have axis_der (f p : SpaceModel→ℝ) (q : f=ᶠ[𝓝 x] p) (i : Ix3) :
      normCutSpatialPartial f x i=normCutSpatialPartial p x i :=
    congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) q.fderiv_eq
  have Γ (i k : Ix3) :
      normCutIntrinsicGamma g x (endUnitAxis i) (endUnitAxis k) i=
      normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i := by
    rw [norm_original_true_spatial_Christoffel_axes,norm_original_true_spatial_Christoffel_axes,
      H.self_of_nhds]
    apply Finset.sum_congr rfl
    intro l _
    have Hd (m n r : Ix3) :
        normCutSpatialPartial (fun y=>g y m n) x r=normCutSpatialPartial (fun y=>h y m n) x r :=
      axis_der _ _ (H.mono (fun y hy=>congrFun (congrFun hy m) n)) r
    rw [Hd k l i,Hd i l k,Hd i k l]
  have Div (F G : SpaceModel→Tangent) (q : G=ᶠ[𝓝 x] F) :
      actualHorizontalIntrinsicDivergence g G x=actualHorizontalIntrinsicDivergence h F x := by
    unfold actualHorizontalIntrinsicDivergence
    apply Finset.sum_congr rfl
    intro i _
    rw [axis_der _ _ (q.mono (fun y hy=>congrFun hy i)) i]
    congr 1
    exact Finset.sum_congr rfl (fun k _=>by rw [Γ i k,q.self_of_nhds])
  have c : actualNativeSwitchScalar C D x=actualNativeSwitchScalar A B x := by
    funext i
    unfold actualNativeSwitchScalar
    rw [a.self_of_nhds,b.self_of_nhds,axis_der C A a i,axis_der D B b i]
  unfold actualNativeSwitchIntrinsicDensity
  rw [Div E V e,Div J W j,c,a.self_of_nhds,b.self_of_nhds,e.self_of_nhds]

theorem actual_native_cutoff_switch_Stokes_local
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (A B χ : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (hA : ContDiffOn ℝ ∞ A Ω) (hB : ContDiffOn ℝ ∞ B Ω)
    (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) (sub : tsupport χ⊆Ω)
    (hE : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) Ω) (hJ : ∀ i,ContDiffOn ℝ ∞ (fun y=>J y i) Ω)
    (l u k v a b : ℝ) (lu : l≤u) (kv : k≤v) (ab : a≤b)
    (edge₁ : ∀ y t,χ (actualSpaceCubeCL.symm ((u,y),t))=0 ∧ χ (actualSpaceCubeCL.symm ((l,y),t))=0)
    (edge₂ : ∀ x t,χ (actualSpaceCubeCL.symm ((x,v),t))=0 ∧ χ (actualSpaceCubeCL.symm ((x,k),t))=0) :
    let R := actualNativeSpinCollarBox l u k v a b
    let μ := (actualSpinRectMeasure l u).prod (actualSpinRectMeasure k v)
    let V := actualNativeSwitchVector A B E J
    (∫ x in actualSpaceCubeEquiv ⁻¹' R,
      actualHorizontalChartDensity h x*(χ x*actualNativeSwitchIntrinsicDensity h A B E J x+
        dot (fun i=>normCutSpatialPartial χ x i) (V x)))=
      (∫ q,χ (actualSpaceCubeCL.symm (q,b))*actualNativeSpinCollarFace h V b q ∂μ)-
        (∫ q,χ (actualSpaceCubeCL.symm (q,a))*actualNativeSpinCollarFace h V a q ∂μ) := by
  dsimp only
  obtain ⟨p,pd,_,ps,pb,p1⟩ := actual_native_compact_spatial_plateau hK O sub
  let g := actualNativeSpatialExtendMetric p h
  let C := fun y=>p y*A y
  let D := fun y=>p y*B y
  let F := fun y i=>p y*E y i
  let G := fun y i=>p y*J y i
  obtain ⟨Hg,sg,pg⟩ := actual_native_cutoff_metric_extension O p h pd ps pb H sy po
  have HS := actual_native_cutoff_switch_Stokes g Hg sg pg C D χ F G
    (actual_native_cutoff_local_smooth_product O p A pd ps hA)
    (actual_native_cutoff_local_smooth_product O p B pd ps hB) hχ
    (fun i=>actual_native_cutoff_local_smooth_product O p _ pd ps (hE i))
    (fun i=>actual_native_cutoff_local_smooth_product O p _ pd ps (hJ i))
    l u k v a b lu kv ab edge₁ edge₂
  dsimp only at HS
  have one (x : SpaceModel) (hx : x∈tsupport χ) : p=ᶠ[𝓝 x] (fun _=>1) :=
    p1.filter_mono (nhds_le_nhdsSet hx)
  have germs (x : SpaceModel) (hx : x∈tsupport χ) :
      g=ᶠ[𝓝 x] h ∧ C=ᶠ[𝓝 x] A ∧ D=ᶠ[𝓝 x] B ∧ F=ᶠ[𝓝 x] E ∧ G=ᶠ[𝓝 x] J := by
    have q := one x hx
    refine ⟨(actual_native_cutoff_metric_extension_germ p h p1).filter_mono (nhds_le_nhdsSet hx),
      q.mono ?_,q.mono ?_,q.mono ?_,q.mono ?_⟩
    · intro y hy
      change p y=1 at hy
      simp [C,hy]
    · intro y hy
      change p y=1 at hy
      simp [D,hy]
    · intro y hy
      change p y=1 at hy
      funext i
      simp [F,hy]
    · intro y hy
      change p y=1 at hy
      funext i
      simp [G,hy]
  have read (x : SpaceModel) :
      actualHorizontalChartDensity g x*(χ x*actualNativeSwitchIntrinsicDensity g C D F G x+
        dot (fun i=>normCutSpatialPartial χ x i) (actualNativeSwitchVector C D F G x))=
      actualHorizontalChartDensity h x*(χ x*actualNativeSwitchIntrinsicDensity h A B E J x+
        dot (fun i=>normCutSpatialPartial χ x i) (actualNativeSwitchVector A B E J x)) := by
    by_cases q : x∈tsupport χ
    · obtain ⟨gH,aH,bH,eH,jH⟩ := germs x q
      have V : actualNativeSwitchVector C D F G x=actualNativeSwitchVector A B E J x := by
        unfold actualNativeSwitchVector
        rw [aH.self_of_nhds,bH.self_of_nhds,eH.self_of_nhds,jH.self_of_nhds]
      rw [actual_native_switched_same_chart_germ h g A B C D E J F G x gH aH bH eH jH,V]
      unfold actualHorizontalChartDensity
      rw [gH.self_of_nhds]
    · have off : ∀ᶠ y in 𝓝 x,y∉tsupport χ := isClosed_closure.isOpen_compl.mem_nhds q
      have e : χ=ᶠ[𝓝 x] (fun _=>0) :=
        off.mono
          (fun y hy=>image_eq_zero_of_notMem_tsupport hy)
      have z (i : Ix3) : normCutSpatialPartial χ x i=0 := by
        unfold normCutSpatialPartial
        rw [e.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,zero_apply]
      simp [e.self_of_nhds,z,dot]
  have face (r : ℝ) (q : ℝ×ℝ) :
      χ (actualSpaceCubeCL.symm (q,r))*
        actualNativeSpinCollarFace g (actualNativeSwitchVector C D F G) r q=
      χ (actualSpaceCubeCL.symm (q,r))*
        actualNativeSpinCollarFace h (actualNativeSwitchVector A B E J) r q := by
    let x := actualSpaceCubeCL.symm (q,r)
    by_cases r : x∈tsupport χ
    · obtain ⟨gH,aH,bH,eH,jH⟩ := germs x r
      unfold actualNativeSpinCollarFace
      dsimp only
      change χ x*(nativeSpinFaceMetricArea (g x)*
        nativeSpinMetricPair (g x) (actualNativeSwitchVector C D F G x) (nativeSpinFaceNormal (g x)))=_
      unfold actualNativeSwitchVector
      rw [gH.self_of_nhds,aH.self_of_nhds,bH.self_of_nhds,eH.self_of_nhds,jH.self_of_nhds]
    · change χ x*_ = χ x*_
      rw [image_eq_zero_of_notMem_tsupport r,zero_mul,zero_mul]
  simpa only [read,face] using HS

#print axioms actual_native_switched_same_chart_germ
#print axioms actual_native_cutoff_switch_Stokes_local
end
end EMClassification.Tod3.SwitchedFlux
