import C30RSeatHorizontalPhysicalOverlap

namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p q l : H.outside}

abbrev c30rBasicDifference (U : Set SpaceTimeModel) (v w : SpaceTimeModel→V4) (ζ : SpaceTimeModel→ℝ) : Prop :=
  ContDiffOn ℝ ∞ ζ U ∧ translationInvariantOn (eAxis 0) ζ U ∧ ∀ x∈U,HasFDerivAt ζ (c30rGaugeOne (w x-v x)) x

def c30rPhysicalTriple (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q) (L : ActualAffinePhysicalBox H l)
    (w v h : SpaceTimeModel→V4) (u z k : SpaceTimeModel) : Prop :=
  ∃ (U : Set SpaceTimeModel) (f g : SpaceTimeModel→SpaceTimeModel),IsOpen U ∧ Convex ℝ U ∧ u∈U ∧
    U⊆W.dom ∧ MapsTo f U V.dom ∧ MapsTo g U L.dom ∧ f u=z ∧ g u=k ∧
    (∀ x∈U,V.read (f x)=W.read x ∧ L.read (g x)=W.read x) ∧
    ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧
    let v' := c30rReadOne f v
    let h' := c30rReadOne g h
    (∀ a∈U,∀ b∈U,∀ c∈U, ∃ α β γ:SpaceTimeModel→ℝ,
      α a=0 ∧ β b=0 ∧ γ c=0 ∧ c30rBasicDifference U w v' α ∧ c30rBasicDifference U v' h' β ∧ c30rBasicDifference U h' w γ) ∧
    (∀ α β γ:SpaceTimeModel→ℝ,c30rBasicDifference U w v' α → c30rBasicDifference U v' h' β → c30rBasicDifference U h' w γ →
      ∀ x∈U,α x+β x+γ x=α u+β u+γ u)

theorem c30rProvePhysicalTriple
    (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q) (L : ActualAffinePhysicalBox H l)
    (Q : ActualNormalizedErnstPotentials H) (WO : W.c30rPositive Q) (VO : V.c30rPositive Q) (LO : L.c30rPositive Q)
    (s : ℝ) (w v h : SpaceTimeModel→V4) (cw : W.c30rPrimitive Q s w) (cv : V.c30rPrimitive Q s v) (ch : L.c30rPrimitive Q s h)
    (u z k : SpaceTimeModel) (hw : u∈W.dom) (hv : z∈V.dom) (hl : k∈L.dom)
    (eqv : W.read u=V.read z) (eql : W.read u=L.read k) :
    c30rPhysicalTriple W V L w v h u z k := by
  obtain ⟨A,f,ao,au,aw,av,fu,fs,fr,ft⟩ := c30rNativeBoxOverlap W V u z hw hv eqv
  obtain ⟨B,g,bo,bu,bw,bl,gu,gs,gr,gt⟩ := c30rNativeBoxOverlap W L u k hw hl eql
  obtain ⟨e,ep,sub⟩ := Metric.mem_nhds_iff.mp ((ao.inter bo).mem_nhds (show u∈A∩B from ⟨au,bu⟩))
  let U := Metric.ball u e
  have un : u∈U := Metric.mem_ball_self ep
  have uo : IsOpen U := Metric.isOpen_ball
  have uc : Convex ℝ U := convex_ball u e
  have uA : U⊆A := fun x hx=>(sub hx).1
  have uB : U⊆B := fun x hx=>(sub hx).2
  have uW : U⊆W.dom := uA.trans aw
  have vs := c30rRereadPrimitive W V Q WO VO f U uo uW (fun _ hx=>av (uA hx))
    (fs.mono uA) (fun x hx=>fr x (uA hx)) (fun x hx=>ft x (uA hx)) s v cv.1 cv.2.1
    (fun y hy=>V.c30rPrimitive_read Q VO s v cv y hy)
  have hs := c30rRereadPrimitive W L Q WO LO g U uo uW (fun _ hx=>bl (uB hx))
    (gs.mono uB) (fun x hx=>gr x (uB hx)) (fun x hx=>gt x (uB hx)) s h ch.1 ch.2.1
    (fun y hy=>L.c30rPrimitive_read Q LO s h ch y hy)
  let R := fun x i j=>(registeredPrimitiveTheta (W.c30rU Q) (W.originalCorrected Q.a Q.b) s x i j).re
  let D := fun x=>1-actualPhysicalD H Q.a Q.b Q.ψ s (W.read x).val
  let PropW := fun t : SpaceTimeModel→V4=>
    (∀ i,ContDiffOn ℝ ∞ (fun y=>t y i) U) ∧ (∀ y∈U,t y 0=D y) ∧ ∀ y∈U,∀ i j,realExteriorChart t y i j=R y i j
  have wP : PropW w := ⟨fun i=>(cw.1 i).mono uW,fun x hx=>cw.2.1 x (uW hx),fun x hx i j=>
    (W.c30rPrimitive_read Q WO s w cw x (uW hx) i j).trans (W.physicalTheta_reads_registered Q.o WO Q.a Q.b Q.ψ s x (uW hx) i j)⟩
  have vP : PropW (c30rReadOne f v) := vs
  have hP : PropW (c30rReadOne g h) := hs
  have pair (a b : SpaceTimeModel→V4) (aG : PropW a) (bG : PropW b) (t : SpaceTimeModel) (ht : t∈U) :
      ∃ ζ : SpaceTimeModel→ℝ,ζ t=0 ∧ c30rBasicDifference U a b ζ := by
    apply c30rOverlapPotential U uo uc t ht a b aG.1 bG.1 (fun x hx=>(bG.2.1 x hx).trans (aG.2.1 x hx).symm)
    intro x hx; funext i j
    rw [actual_realEmb_exterior b x (fun k=>((bG.1 k x hx).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)),
      actual_realEmb_exterior a x (fun k=>((aG.1 k x hx).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp))]
    exact congrArg ((↑):ℝ→ℂ) ((bG.2.2 x hx i j).trans (aG.2.2 x hx i j).symm)
  refine ⟨U,f,g,uo,uc,un,uW,(fun _ hx=>av (uA hx)),(fun _ hx=>bl (uB hx)),fu,gu,
    (fun x hx=>⟨fr x (uA hx),gr x (uB hx)⟩),fs.mono uA,gs.mono uB,?_,?_⟩
  · intro a ha b hb c hc
    obtain ⟨α,az,ap⟩ := pair _ _ wP vP a ha
    obtain ⟨β,bz,bp⟩ := pair _ _ vP hP b hb
    obtain ⟨γ,cz,cp⟩ := pair _ _ hP wP c hc
    exact ⟨α,β,γ,az,bz,cz,ap,bp,cp⟩
  · intro α β γ ap bp cp
    exact c30rTripleShiftConstant U uo uc.isPreconnected _ _ _ α β γ u un ap.2.2 bp.2.2 cp.2.2

#print axioms c30rProvePhysicalTriple
end
end EMClassification.Tod3.ChartCovariance
