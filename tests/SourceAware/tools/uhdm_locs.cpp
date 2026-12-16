// Prints every reachable-from-restore UHDM object as one line:
// type | name | fullname-or-parent | file | line:col-endline:endcol
// Optional filter: substring that must appear in the line.
#include <uhdm/Serializer.h>
#include <uhdm/uhdm.h>

#include <iostream>
#include <sstream>
using namespace UHDM;
int main(int argc, char** argv) {
  Serializer s;
  s.Restore(std::string(argv[1]));
  std::string filt = argc > 2 ? argv[2] : "";
  auto all = s.AllObjects();
  size_t n = 0, withLoc = 0, withEnd = 0, withFile = 0;
  for (auto& [p, idx] : all) {
    ++n;
    if (p->VpiLineNo()) ++withLoc;
    if (p->VpiEndLineNo()) ++withEnd;
    if (!p->VpiFile().empty()) ++withFile;
    std::ostringstream os;
    os << UhdmName(p->UhdmType()) << " | " << p->VpiName() << " | ";
    if (const auto* par = p->VpiParent())
      os << "parent=" << UhdmName(par->UhdmType()) << ":" << par->VpiName();
    os << " | " << p->VpiFile() << " | " << p->VpiLineNo() << ":"
       << p->VpiColumnNo() << "-" << p->VpiEndLineNo() << ":"
       << p->VpiEndColumnNo();
    std::string line = os.str();
    if (!filt.empty() && line.find(filt) == std::string::npos) continue;
    std::cout << line << "\n";
  }
  std::cerr << "objects=" << n << " withLine=" << withLoc
            << " withEndLine=" << withEnd << " withFile=" << withFile << "\n";
}
