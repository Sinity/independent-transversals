import Direct
namespace Fiber29

def edge := Net.leaf .root 0
def path := Net.leaf edge 0
def triangle := Net.chord path 0 2

example : count .root (fun _ => false) (fun _ => 1) = 1 := by decide
example : count .root (fun _ => true) (fun _ => 1) = 0 := by decide
example : response edge (fun _ => false) [true] 1 = 0 := by decide
example : response edge (fun i => i == 1) [true] 1 = 1 := by decide
example : coloured path 2 (fun _ => false) [true,true] 1 -
    coloured path 2 (fun i => i == 1) [true,true] 1 = 2 := by decide
example : coloured triangle 2 (fun _ => false) [true,false,true] 1 =
    coloured triangle 2 (fun i => i == 2) [true,false,true] 1 := by decide
example : coloured triangle 2 (fun _ => false) [true,true,true] 1 -
    coloured triangle 2 (fun i => i == 2) [true,true,true] 1 = -4 := by decide
example : coloured triangle 0 (fun _ => false) [true,true,true] 1 = 0 := by decide
end Fiber29
