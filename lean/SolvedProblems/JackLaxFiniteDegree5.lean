module
public import SolvedProblems.JackLaxFiniteBasis

@[expose] public section
namespace JackLaxFinite
namespace Degree5

def jack_1_1_1_1_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-10]⟩, ⟨0,[2,2,1],[15]⟩, ⟨0,[3,1,1],[20]⟩, ⟨0,[3,2],[-20]⟩, ⟨0,[4,1],[-30]⟩, ⟨0,[5],[24]⟩]

def jack_2_1_1_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-6,1]⟩, ⟨0,[2,2,1],[3,-3]⟩, ⟨0,[3,1,1],[8,-3]⟩, ⟨0,[3,2],[0,5]⟩, ⟨0,[4,1],[-6,6]⟩, ⟨0,[5],[0,-6]⟩]

def jack_2_2_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-4,2]⟩, ⟨0,[2,2,1],[3,-1,1]⟩, ⟨0,[3,1,1],[2,-6]⟩, ⟨0,[3,2],[-2,0,-2]⟩, ⟨0,[4,1],[0,7,-1]⟩, ⟨0,[5],[0,-2,2]⟩]

def jack_3_1_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-3,3]⟩, ⟨0,[2,2,1],[0,-5]⟩, ⟨0,[3,1,1],[2,-4,2]⟩, ⟨0,[3,2],[0,2,-2]⟩, ⟨0,[4,1],[0,4,-4]⟩, ⟨0,[5],[0,0,4]⟩]

def jack_3_2 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-2,4]⟩, ⟨0,[2,2,1],[1,-1,3]⟩, ⟨0,[3,1,1],[0,-6,2]⟩, ⟨0,[3,2],[0,2,0,2]⟩, ⟨0,[4,1],[0,1,-7]⟩, ⟨0,[5],[0,0,2,-2]⟩]

def jack_4_1 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-1,6]⟩, ⟨0,[2,2,1],[0,-3,3]⟩, ⟨0,[3,1,1],[0,-3,8]⟩, ⟨0,[3,2],[0,0,-5]⟩, ⟨0,[4,1],[0,0,-6,6]⟩, ⟨0,[5],[0,0,0,-6]⟩]

def jack_5 : List Term :=
  [⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[0,10]⟩, ⟨0,[2,2,1],[0,0,15]⟩, ⟨0,[3,1,1],[0,0,20]⟩, ⟨0,[3,2],[0,0,0,20]⟩, ⟨0,[4,1],[0,0,0,30]⟩, ⟨0,[5],[0,0,0,0,24]⟩]

def witness0 : Witness :=
  ⟨[1,1,1,1,1],(0,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-10]⟩, ⟨0,[2,2,1],[15]⟩, ⟨0,[3,1,1],[20]⟩, ⟨0,[3,2],[-20]⟩, ⟨0,[4,1],[-30]⟩, ⟨0,[5],[24]⟩, ⟨1,[1,1,1,1],[0,1]⟩, ⟨1,[2,1,1],[0,-6]⟩, ⟨1,[2,2],[0,3]⟩, ⟨1,[3,1],[0,8]⟩, ⟨1,[4],[0,-6]⟩, ⟨2,[1,1,1],[0,-4]⟩, ⟨2,[2,1],[0,12]⟩, ⟨2,[3],[0,-8]⟩, ⟨3,[1,1],[0,12]⟩, ⟨3,[2],[0,-12]⟩, ⟨4,[1],[0,-24]⟩, ⟨5,[],[0,24]⟩]⟩

def witness1 : Witness :=
  ⟨[1,1,1,1,1],(5,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-10]⟩, ⟨0,[2,2,1],[15]⟩, ⟨0,[3,1,1],[20]⟩, ⟨0,[3,2],[-20]⟩, ⟨0,[4,1],[-30]⟩, ⟨0,[5],[24]⟩, ⟨1,[1,1,1,1],[-5]⟩, ⟨1,[2,1,1],[30]⟩, ⟨1,[2,2],[-15]⟩, ⟨1,[3,1],[-40]⟩, ⟨1,[4],[30]⟩, ⟨2,[1,1,1],[20]⟩, ⟨2,[2,1],[-60]⟩, ⟨2,[3],[40]⟩, ⟨3,[1,1],[-60]⟩, ⟨3,[2],[60]⟩, ⟨4,[1],[120]⟩, ⟨5,[],[-120]⟩]⟩

def witness2 : Witness :=
  ⟨[2,1,1,1],(0,2),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-6,1]⟩, ⟨0,[2,2,1],[3,-3]⟩, ⟨0,[3,1,1],[8,-3]⟩, ⟨0,[3,2],[0,5]⟩, ⟨0,[4,1],[-6,6]⟩, ⟨0,[5],[0,-6]⟩, ⟨1,[1,1,1,1],[0,2]⟩, ⟨1,[2,1,1],[0,-9]⟩, ⟨1,[2,2],[0,3]⟩, ⟨1,[3,1],[0,10]⟩, ⟨1,[4],[0,-6]⟩, ⟨2,[1,1,1],[0,-3,2]⟩, ⟨2,[2,1],[0,3,-6]⟩, ⟨2,[3],[0,0,4]⟩, ⟨3,[1,1],[0,6,-6]⟩, ⟨3,[2],[0,0,6]⟩, ⟨4,[1],[0,-6,12]⟩, ⟨5,[],[0,0,-12]⟩]⟩

def witness3 : Witness :=
  ⟨[2,1,1,1],(1,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-6,1]⟩, ⟨0,[2,2,1],[3,-3]⟩, ⟨0,[3,1,1],[8,-3]⟩, ⟨0,[3,2],[0,5]⟩, ⟨0,[4,1],[-6,6]⟩, ⟨0,[5],[0,-6]⟩, ⟨1,[1,1,1,1],[-1,1]⟩, ⟨1,[2,1,1],[6,-2,1]⟩, ⟨1,[2,2],[-3,-1,-1]⟩, ⟨1,[3,1],[-8,0,-2]⟩, ⟨1,[4],[6,2,2]⟩, ⟨2,[1,1,1],[0,-5]⟩, ⟨2,[2,1],[0,7,-2]⟩, ⟨2,[3],[0,-2,2]⟩, ⟨3,[1,1],[0,11,-1]⟩, ⟨3,[2],[0,-3,3]⟩, ⟨4,[1],[0,-14,4]⟩, ⟨5,[],[0,6,-6]⟩]⟩

def witness4 : Witness :=
  ⟨[2,1,1,1],(4,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-6,1]⟩, ⟨0,[2,2,1],[3,-3]⟩, ⟨0,[3,1,1],[8,-3]⟩, ⟨0,[3,2],[0,5]⟩, ⟨0,[4,1],[-6,6]⟩, ⟨0,[5],[0,-6]⟩, ⟨1,[1,1,1,1],[-4]⟩, ⟨1,[2,1,1],[12,-3]⟩, ⟨1,[2,2],[0,3]⟩, ⟨1,[3,1],[-8,6]⟩, ⟨1,[4],[0,-6]⟩, ⟨2,[1,1,1],[12,-1]⟩, ⟨2,[2,1],[-12,9]⟩, ⟨2,[3],[0,-8]⟩, ⟨3,[1,1],[-24,6]⟩, ⟨3,[2],[0,-12]⟩, ⟨4,[1],[24,-18]⟩, ⟨5,[],[0,24]⟩]⟩

def witness5 : Witness :=
  ⟨[2,2,1],(0,2),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-4,2]⟩, ⟨0,[2,2,1],[3,-1,1]⟩, ⟨0,[3,1,1],[2,-6]⟩, ⟨0,[3,2],[-2,0,-2]⟩, ⟨0,[4,1],[0,7,-1]⟩, ⟨0,[5],[0,-2,2]⟩, ⟨1,[1,1,1,1],[0,2]⟩, ⟨1,[2,1,1],[0,-5,2]⟩, ⟨1,[2,2],[0,1,-1]⟩, ⟨1,[3,1],[0,2,-4]⟩, ⟨1,[4],[0,0,3]⟩, ⟨2,[1,1,1],[0,-3,2]⟩, ⟨2,[2,1],[0,5,-1,2]⟩, ⟨2,[3],[0,-2,-1,-2]⟩, ⟨3,[1,1],[0,2,-8]⟩, ⟨3,[2],[0,-2,1,-2]⟩, ⟨4,[1],[0,0,11,-2]⟩, ⟨5,[],[0,0,-4,4]⟩]⟩

def witness6 : Witness :=
  ⟨[2,2,1],(2,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-4,2]⟩, ⟨0,[2,2,1],[3,-1,1]⟩, ⟨0,[3,1,1],[2,-6]⟩, ⟨0,[3,2],[-2,0,-2]⟩, ⟨0,[4,1],[0,7,-1]⟩, ⟨0,[5],[0,-2,2]⟩, ⟨1,[1,1,1,1],[-2,1]⟩, ⟨1,[2,1,1],[6,-2,2]⟩, ⟨1,[2,2],[0,5,3,1]⟩, ⟨1,[3,1],[-4,0,-4]⟩, ⟨1,[4],[0,-4,-1,-1]⟩, ⟨2,[1,1,1],[2,-6]⟩, ⟨2,[2,1],[-6,0,-6]⟩, ⟨2,[3],[4,6,6]⟩, ⟨3,[1,1],[0,14,-2]⟩, ⟨3,[2],[0,-8,-2,-2]⟩, ⟨4,[1],[0,-10,10]⟩, ⟨5,[],[0,4,-6,2]⟩]⟩

def witness7 : Witness :=
  ⟨[2,2,1],(3,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-4,2]⟩, ⟨0,[2,2,1],[3,-1,1]⟩, ⟨0,[3,1,1],[2,-6]⟩, ⟨0,[3,2],[-2,0,-2]⟩, ⟨0,[4,1],[0,7,-1]⟩, ⟨0,[5],[0,-2,2]⟩, ⟨1,[1,1,1,1],[-3]⟩, ⟨1,[2,1,1],[6,-4]⟩, ⟨1,[2,2],[-3,-1,-1]⟩, ⟨1,[3,1],[0,8]⟩, ⟨1,[4],[0,-3,1]⟩, ⟨2,[1,1,1],[6,-2]⟩, ⟨2,[2,1],[-6,4,-2]⟩, ⟨2,[3],[0,-2,2]⟩, ⟨3,[1,1],[-6,10]⟩, ⟨3,[2],[6,2,4]⟩, ⟨4,[1],[0,-18,2]⟩, ⟨5,[],[0,6,-6]⟩]⟩

def witness8 : Witness :=
  ⟨[3,1,1],(0,3),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-3,3]⟩, ⟨0,[2,2,1],[0,-5]⟩, ⟨0,[3,1,1],[2,-4,2]⟩, ⟨0,[3,2],[0,2,-2]⟩, ⟨0,[4,1],[0,4,-4]⟩, ⟨0,[5],[0,0,4]⟩, ⟨1,[1,1,1,1],[0,3]⟩, ⟨1,[2,1,1],[0,-7,3]⟩, ⟨1,[2,2],[0,0,-3]⟩, ⟨1,[3,1],[0,4,-4]⟩, ⟨1,[4],[0,0,4]⟩, ⟨2,[1,1,1],[0,-2,6]⟩, ⟨2,[2,1],[0,0,-12]⟩, ⟨2,[3],[0,0,4]⟩, ⟨3,[1,1],[0,2,-8,6]⟩, ⟨3,[2],[0,0,2,-6]⟩, ⟨4,[1],[0,0,8,-12]⟩, ⟨5,[],[0,0,0,12]⟩]⟩

def witness9 : Witness :=
  ⟨[3,1,1],(1,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-3,3]⟩, ⟨0,[2,2,1],[0,-5]⟩, ⟨0,[3,1,1],[2,-4,2]⟩, ⟨0,[3,2],[0,2,-2]⟩, ⟨0,[4,1],[0,4,-4]⟩, ⟨0,[5],[0,0,4]⟩, ⟨1,[1,1,1,1],[-1,1]⟩, ⟨1,[2,1,1],[3,-1,3]⟩, ⟨1,[2,2],[0,1,-1]⟩, ⟨1,[3,1],[-2,1,-1,2]⟩, ⟨1,[4],[0,-2,-1,-2]⟩, ⟨2,[1,1,1],[0,-5]⟩, ⟨2,[2,1],[0,4,-4]⟩, ⟨2,[3],[0,-2,-1,-2]⟩, ⟨3,[1,1],[0,5,-5]⟩, ⟨3,[2],[0,0,5]⟩, ⟨4,[1],[0,-2,9,-2]⟩, ⟨5,[],[0,0,-4,4]⟩]⟩

def witness10 : Witness :=
  ⟨[3,1,1],(3,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-3,3]⟩, ⟨0,[2,2,1],[0,-5]⟩, ⟨0,[3,1,1],[2,-4,2]⟩, ⟨0,[3,2],[0,2,-2]⟩, ⟨0,[4,1],[0,4,-4]⟩, ⟨0,[5],[0,0,4]⟩, ⟨1,[1,1,1,1],[-3]⟩, ⟨1,[2,1,1],[3,-7]⟩, ⟨1,[2,2],[0,3]⟩, ⟨1,[3,1],[0,4,-4]⟩, ⟨1,[4],[0,0,4]⟩, ⟨2,[1,1,1],[6,-2]⟩, ⟨2,[2,1],[0,12]⟩, ⟨2,[3],[0,0,4]⟩, ⟨3,[1,1],[-6,8,-2]⟩, ⟨3,[2],[0,-6,2]⟩, ⟨4,[1],[0,-12,8]⟩, ⟨5,[],[0,0,-12]⟩]⟩

def witness11 : Witness :=
  ⟨[3,2],(0,3),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-2,4]⟩, ⟨0,[2,2,1],[1,-1,3]⟩, ⟨0,[3,1,1],[0,-6,2]⟩, ⟨0,[3,2],[0,2,0,2]⟩, ⟨0,[4,1],[0,1,-7]⟩, ⟨0,[5],[0,0,2,-2]⟩, ⟨1,[1,1,1,1],[0,3]⟩, ⟨1,[2,1,1],[0,-4,6]⟩, ⟨1,[2,2],[0,1,1,3]⟩, ⟨1,[3,1],[0,0,-8]⟩, ⟨1,[4],[0,0,1,-3]⟩, ⟨2,[1,1,1],[0,-2,6]⟩, ⟨2,[2,1],[0,2,-4,6]⟩, ⟨2,[3],[0,0,2,-2]⟩, ⟨3,[1,1],[0,0,-10,6]⟩, ⟨3,[2],[0,0,4,2,6]⟩, ⟨4,[1],[0,0,2,-18]⟩, ⟨5,[],[0,0,0,6,-6]⟩]⟩

def witness12 : Witness :=
  ⟨[3,2],(1,2),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-2,4]⟩, ⟨0,[2,2,1],[1,-1,3]⟩, ⟨0,[3,1,1],[0,-6,2]⟩, ⟨0,[3,2],[0,2,0,2]⟩, ⟨0,[4,1],[0,1,-7]⟩, ⟨0,[5],[0,0,2,-2]⟩, ⟨1,[1,1,1,1],[-1,2]⟩, ⟨1,[2,1,1],[2,-2,6]⟩, ⟨1,[2,2],[-1,-3,-5]⟩, ⟨1,[3,1],[0,4,0,4]⟩, ⟨1,[4],[0,-1,-1,-4]⟩, ⟨2,[1,1,1],[0,-6,2]⟩, ⟨2,[2,1],[0,6,0,6]⟩, ⟨2,[3],[0,0,6,6,4]⟩, ⟨3,[1,1],[0,2,-14]⟩, ⟨3,[2],[0,-2,-2,-8]⟩, ⟨4,[1],[0,0,10,-10]⟩, ⟨5,[],[0,0,-2,6,-4]⟩]⟩

def witness13 : Witness :=
  ⟨[3,2],(2,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-2,4]⟩, ⟨0,[2,2,1],[1,-1,3]⟩, ⟨0,[3,1,1],[0,-6,2]⟩, ⟨0,[3,2],[0,2,0,2]⟩, ⟨0,[4,1],[0,1,-7]⟩, ⟨0,[5],[0,0,2,-2]⟩, ⟨1,[1,1,1,1],[-2]⟩, ⟨1,[2,1,1],[2,-5]⟩, ⟨1,[2,2],[0,1,-1]⟩, ⟨1,[3,1],[0,4,-2]⟩, ⟨1,[4],[0,0,3]⟩, ⟨2,[1,1,1],[2,-3]⟩, ⟨2,[2,1],[-2,1,-5]⟩, ⟨2,[3],[0,-2,-1,-2]⟩, ⟨3,[1,1],[0,8,-2]⟩, ⟨3,[2],[0,-2,1,-2]⟩, ⟨4,[1],[0,-2,11]⟩, ⟨5,[],[0,0,-4,4]⟩]⟩

def witness14 : Witness :=
  ⟨[4,1],(0,4),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-1,6]⟩, ⟨0,[2,2,1],[0,-3,3]⟩, ⟨0,[3,1,1],[0,-3,8]⟩, ⟨0,[3,2],[0,0,-5]⟩, ⟨0,[4,1],[0,0,-6,6]⟩, ⟨0,[5],[0,0,0,-6]⟩, ⟨1,[1,1,1,1],[0,4]⟩, ⟨1,[2,1,1],[0,-3,12]⟩, ⟨1,[2,2],[0,0,-3]⟩, ⟨1,[3,1],[0,0,-6,8]⟩, ⟨1,[4],[0,0,0,-6]⟩, ⟨2,[1,1,1],[0,-1,12]⟩, ⟨2,[2,1],[0,0,-9,12]⟩, ⟨2,[3],[0,0,0,-8]⟩, ⟨3,[1,1],[0,0,-6,24]⟩, ⟨3,[2],[0,0,0,-12]⟩, ⟨4,[1],[0,0,0,-18,24]⟩, ⟨5,[],[0,0,0,0,-24]⟩]⟩

def witness15 : Witness :=
  ⟨[4,1],(1,1),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-1,6]⟩, ⟨0,[2,2,1],[0,-3,3]⟩, ⟨0,[3,1,1],[0,-3,8]⟩, ⟨0,[3,2],[0,0,-5]⟩, ⟨0,[4,1],[0,0,-6,6]⟩, ⟨0,[5],[0,0,0,-6]⟩, ⟨1,[1,1,1,1],[-1,1]⟩, ⟨1,[2,1,1],[1,-2,6]⟩, ⟨1,[2,2],[0,1,1,3]⟩, ⟨1,[3,1],[0,2,0,8]⟩, ⟨1,[4],[0,0,2,2,6]⟩, ⟨2,[1,1,1],[0,-5]⟩, ⟨2,[2,1],[0,2,-7]⟩, ⟨2,[3],[0,0,2,-2]⟩, ⟨3,[1,1],[0,1,-11]⟩, ⟨3,[2],[0,0,3,-3]⟩, ⟨4,[1],[0,0,4,-14]⟩, ⟨5,[],[0,0,0,6,-6]⟩]⟩

def witness16 : Witness :=
  ⟨[4,1],(2,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[-1,6]⟩, ⟨0,[2,2,1],[0,-3,3]⟩, ⟨0,[3,1,1],[0,-3,8]⟩, ⟨0,[3,2],[0,0,-5]⟩, ⟨0,[4,1],[0,0,-6,6]⟩, ⟨0,[5],[0,0,0,-6]⟩, ⟨1,[1,1,1,1],[-2]⟩, ⟨1,[2,1,1],[0,-9]⟩, ⟨1,[2,2],[0,0,-3]⟩, ⟨1,[3,1],[0,0,-10]⟩, ⟨1,[4],[0,0,0,-6]⟩, ⟨2,[1,1,1],[2,-3]⟩, ⟨2,[2,1],[0,6,-3]⟩, ⟨2,[3],[0,0,4]⟩, ⟨3,[1,1],[0,6,-6]⟩, ⟨3,[2],[0,0,6]⟩, ⟨4,[1],[0,0,12,-6]⟩, ⟨5,[],[0,0,0,12]⟩]⟩

def witness17 : Witness :=
  ⟨[5],(0,5),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[0,10]⟩, ⟨0,[2,2,1],[0,0,15]⟩, ⟨0,[3,1,1],[0,0,20]⟩, ⟨0,[3,2],[0,0,0,20]⟩, ⟨0,[4,1],[0,0,0,30]⟩, ⟨0,[5],[0,0,0,0,24]⟩, ⟨1,[1,1,1,1],[0,5]⟩, ⟨1,[2,1,1],[0,0,30]⟩, ⟨1,[2,2],[0,0,0,15]⟩, ⟨1,[3,1],[0,0,0,40]⟩, ⟨1,[4],[0,0,0,0,30]⟩, ⟨2,[1,1,1],[0,0,20]⟩, ⟨2,[2,1],[0,0,0,60]⟩, ⟨2,[3],[0,0,0,0,40]⟩, ⟨3,[1,1],[0,0,0,60]⟩, ⟨3,[2],[0,0,0,0,60]⟩, ⟨4,[1],[0,0,0,0,120]⟩, ⟨5,[],[0,0,0,0,0,120]⟩]⟩

def witness18 : Witness :=
  ⟨[5],(1,0),[⟨0,[1,1,1,1,1],[1]⟩, ⟨0,[2,1,1,1],[0,10]⟩, ⟨0,[2,2,1],[0,0,15]⟩, ⟨0,[3,1,1],[0,0,20]⟩, ⟨0,[3,2],[0,0,0,20]⟩, ⟨0,[4,1],[0,0,0,30]⟩, ⟨0,[5],[0,0,0,0,24]⟩, ⟨1,[1,1,1,1],[-1]⟩, ⟨1,[2,1,1],[0,-6]⟩, ⟨1,[2,2],[0,0,-3]⟩, ⟨1,[3,1],[0,0,-8]⟩, ⟨1,[4],[0,0,0,-6]⟩, ⟨2,[1,1,1],[0,-4]⟩, ⟨2,[2,1],[0,0,-12]⟩, ⟨2,[3],[0,0,0,-8]⟩, ⟨3,[1,1],[0,0,-12]⟩, ⟨3,[2],[0,0,0,-12]⟩, ⟨4,[1],[0,0,0,-24]⟩, ⟨5,[],[0,0,0,0,-24]⟩]⟩

def table : List (Witness × List Term) :=
  [(witness0,jack_1_1_1_1_1), (witness1,jack_1_1_1_1_1), (witness2,jack_2_1_1_1), (witness3,jack_2_1_1_1), (witness4,jack_2_1_1_1), (witness5,jack_2_2_1), (witness6,jack_2_2_1), (witness7,jack_2_2_1), (witness8,jack_3_1_1), (witness9,jack_3_1_1), (witness10,jack_3_1_1), (witness11,jack_3_2), (witness12,jack_3_2), (witness13,jack_3_2), (witness14,jack_4_1), (witness15,jack_4_1), (witness16,jack_4_1), (witness17,jack_5), (witness18,jack_5)]

theorem all_labels : (table.map fun z => (z.1.shape,z.1.corner)).toFinset = (allLabels 5).toFinset := by decide

theorem normalized_leading_and_degree : ∀ z ∈ table,
    (z.2.filter fun a => a.parts=List.replicate 5 1) = [⟨0,List.replicate 5 1,[1]⟩] ∧
    (∀ a ∈ z.1.terms, a.marked+a.parts.sum = 5 ∧ a.coefficients.length≤5-a.parts.length+1) := by decide

set_option maxHeartbeats 3000000 in
private theorem checked0 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness0 jack_1_1_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness0,jack_1_1_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked1 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness1 jack_1_1_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness1,jack_1_1_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked2 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness2 jack_2_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness2,jack_2_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked3 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness3 jack_2_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness3,jack_2_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked4 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness4 jack_2_1_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness4,jack_2_1_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked5 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness5 jack_2_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness5,jack_2_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked6 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness6 jack_2_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness6,jack_2_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked7 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness7 jack_2_2_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness7,jack_2_2_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked8 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness8 jack_3_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness8,jack_3_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked9 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness9 jack_3_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness9,jack_3_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked10 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness10 jack_3_1_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness10,jack_3_1_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked11 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness11 jack_3_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness11,jack_3_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked12 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness12 jack_3_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness12,jack_3_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked13 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness13 jack_3_2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness13,jack_3_2,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked14 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness14 jack_4_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness14,jack_4_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked15 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness15 jack_4_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness15,jack_4_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked16 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness16 jack_4_1 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness16,jack_4_1,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked17 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness17 jack_5 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness17,jack_5,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

set_option maxHeartbeats 3000000 in
private theorem checked18 {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    satisfies 5 e f w V witness18 jack_5 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [witness18,jack_5,lax,value,jackAction,content,contentSum,
    coeff,onMonomial,jackOnMonomial,powerMonomial,List.range_succ,List.zipIdx,List.eraseIdx,List.take]
    <;> ring

theorem all_equations {R : Type*} [CommRing R] (e f w : R) (V : ℕ→R) :
    ∀ z ∈ table, satisfies 5 e f w V z.1 z.2 := by
  intro z hz
  simp only [table,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact checked0 .. | exact checked1 .. | exact checked2 .. | exact checked3 .. | exact checked4 .. | exact checked5 .. | exact checked6 .. | exact checked7 .. | exact checked8 .. | exact checked9 .. | exact checked10 .. | exact checked11 .. | exact checked12 .. | exact checked13 .. | exact checked14 .. | exact checked15 .. | exact checked16 .. | exact checked17 .. | exact checked18 ..

end Degree5
end JackLaxFinite
